/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G009.Coordinates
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
def q11EdgeS001G009082P01U : Rat := ((5076605596642133686823 : Rat) / 2503607013248031822500)
def q11EdgeS001G009082P01LogArgument : Rat := ((25819213229293243353154467194768898643833329 : Rat) / 6268048076784730589577862169972671506250000)
def q11EdgeS001G009082P01AtanArgument : Rat := ((5076605596642133686823 : Rat) / 217459985825000000000)
theorem q11EdgeS001G009082P01U_exact : q11EdgeS001G009082X - pinnedEdge 1 = q11EdgeS001G009082P01U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 32 - (12 : Int) * 5007214026496063645000) * (2503607013248031822500 : Int) = (5076605596642133686823 : Int) * 5007214026496063645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G009082X - pinnedEdge 1) = N3.frac (5076605596642133686823) (2503607013248031822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082P01U = N3.frac (5076605596642133686823) (2503607013248031822500) := rfl
  have hInt9 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5076605596642133686823 : Int) * 2503607013248031822500 = (5076605596642133686823 : Int) * 2503607013248031822500 := rfl
  have hBridge12 : (q11EdgeS001G009082X - pinnedEdge 1) = q11EdgeS001G009082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082P01LogArgument_exact : q11EdgeS001G009082P01U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082P01LogArgument := by
  have hBridge1 : q11EdgeS001G009082P01U = N3.frac (5076605596642133686823) (2503607013248031822500) := rfl
  have hInt2 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5076605596642133686823 : Int) * (5076605596642133686823 : Int) * (6268048076784730589577862169972671506250000 : Int) = (25771924383858234152223842194768898643833329 : Int) * 2503607013248031822500 * 2503607013248031822500 := rfl
  have hBridge6 : (q11EdgeS001G009082P01U * q11EdgeS001G009082P01U) = N3.frac (25771924383858234152223842194768898643833329) (6268048076784730589577862169972671506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01U ^ 2) = (q11EdgeS001G009082P01U * q11EdgeS001G009082P01U) := pow_two q11EdgeS001G009082P01U
  have hBridge8 : (q11EdgeS001G009082P01U ^ 2) = N3.frac (25771924383858234152223842194768898643833329) (6268048076784730589577862169972671506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt10 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86983994330000000 : Int) * (86983994330000000 : Int) * (1002887692285556894332457947195627441 : Int) = (7566215269601472148900000000000000 : Int) * 1001442805299212729 * 1001442805299212729 := rfl
  have hBridge14 : (q11EdgeS001G009082Y * q11EdgeS001G009082Y) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G009082Y ^ 2) = (q11EdgeS001G009082Y * q11EdgeS001G009082Y) := pow_two q11EdgeS001G009082Y
  have hBridge16 : (q11EdgeS001G009082Y ^ 2) = N3.frac (7566215269601472148900000000000000) (1002887692285556894332457947195627441) := hBridge15.trans hBridge14
  have hInt17 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002887692285556894332457947195627441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25771924383858234152223842194768898643833329 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 6268048076784730589577862169972671506250000) * (6268048076784730589577862169972671506250000 : Int) = (25819213229293243353154467194768898643833329 : Int) * 6268048076784730589577862169972671506250000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082P01U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (25819213229293243353154467194768898643833329) (6268048076784730589577862169972671506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082P01LogArgument = N3.frac (25819213229293243353154467194768898643833329) (6268048076784730589577862169972671506250000) := rfl
  have hInt23 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25819213229293243353154467194768898643833329 : Int) * 6268048076784730589577862169972671506250000 = (25819213229293243353154467194768898643833329 : Int) * 6268048076784730589577862169972671506250000 := rfl
  have hBridge26 : ((q11EdgeS001G009082P01U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082P01AtanArgument_exact : q11EdgeS001G009082P01U / q11EdgeS001G009082Y = q11EdgeS001G009082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G009082P01U = N3.frac (5076605596642133686823) (2503607013248031822500) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5076605596642133686823 : Int) * 1001442805299212729 * (217459985825000000000 : Int) = (5076605596642133686823 : Int) * 2503607013248031822500 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082P01U / q11EdgeS001G009082Y) = N3.frac (5076605596642133686823) (217459985825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082P01AtanArgument = N3.frac (5076605596642133686823) (217459985825000000000) := rfl
  have hInt10 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5076605596642133686823 : Int) * 217459985825000000000 = (5076605596642133686823 : Int) * 217459985825000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082P01U / q11EdgeS001G009082Y) = q11EdgeS001G009082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082P01LogK : Int := 2
def q11EdgeS001G009082P01LogDown : Rat := ((1132271355367 : Rat) / 1099511627776)
def q11EdgeS001G009082P01LogUp : Rat := ((141533919421 : Rat) / 137438953472)
def q11EdgeS001G009082P01LogY : Rat := ((32759727591 : Rat) / 2231782983143)
theorem q11EdgeS001G009082P01LogK_exact : logRed q11EdgeS001G009082P01LogArgument = q11EdgeS001G009082P01LogK := by
  have hBridge1 : q11EdgeS001G009082P01LogArgument = N3.frac (25819213229293243353154467194768898643833329) (6268048076784730589577862169972671506250000) := rfl
  have hInt2 : (6268048076784730589577862169972671506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1554892414055924988749286789569996216230769 : Int) * 25819213229293243353154467194768898643833329 + (-6404880481981539326635877881469120197158534 : Int) * 6268048076784730589577862169972671506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082P01LogArgument.num = (25819213229293243353154467194768898643833329 : Int) ∧ q11EdgeS001G009082P01LogArgument.den = (6268048076784730589577862169972671506250000 : Nat) := N3.canonical hInt2 (1554892414055924988749286789569996216230769) (-6404880481981539326635877881469120197158534) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25819213229293243353154467194768898643833329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25819213229293243353154467194768898643833329 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25819213229293243353154467194768898643833329 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6268048076784730589577862169972671506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6268048076784730589577862169972671506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6268048076784730589577862169972671506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25819213229293243353154467194768898643833329 : Int) * 1 * (25072192307138922358311448679890686025000000 : Int) = (25819213229293243353154467194768898643833329 : Int) * 6268048076784730589577862169972671506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082P01LogArgument / pow2z (2 : Int)) = N3.frac (25819213229293243353154467194768898643833329) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25819213229293243353154467194768898643833329 : Int) * 3 ≤ (4 : Int) * 25072192307138922358311448679890686025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22831129540675959373782393135256048168500013 rfl
  have hBridge42 : (q11EdgeS001G009082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25072192307138922358311448679890686025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25072192307138922358311448679890686024999999 rfl
  have hInt45 : (2 : Int) * 25072192307138922358311448679890686025000000 ≤ (25819213229293243353154467194768898643833329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27313255073601885342840504224525323881499987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G009082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G009082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25819213229293243353154467194768898643833329 : Int) - (Nat.log2 6268048076784730589577862169972671506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G009082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G009082P01LogDown_exact : rdn (q11EdgeS001G009082P01LogArgument / pow2z q11EdgeS001G009082P01LogK) = q11EdgeS001G009082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P01LogArgument = N3.frac (25819213229293243353154467194768898643833329) (6268048076784730589577862169972671506250000) := rfl
  have hInt10 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25819213229293243353154467194768898643833329 : Int) * 1 * (25072192307138922358311448679890686025000000 : Int) = (25819213229293243353154467194768898643833329 : Int) * 6268048076784730589577862169972671506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P01LogArgument / pow2z q11EdgeS001G009082P01LogK) = N3.frac (25819213229293243353154467194768898643833329) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25072192307138922358311448679890686025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132271355367 : Int) * 25072192307138922358311448679890686025000000 ≤ (25819213229293243353154467194768898643833329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9589156660276635393254197093746787055946304 rfl
  have hInt18 : (25819213229293243353154467194768898643833329 : Int) * 1099511627776 < ((1132271355367 : Int)+1) * 25072192307138922358311448679890686025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15483035646862286965057251586143898969053695 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082P01LogArgument / pow2z q11EdgeS001G009082P01LogK)) = N3.frac (1132271355367) 1099511627776 := root129_rdn_cert (1132271355367 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P01LogDown = N3.frac (1132271355367) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132271355367 : Int) * 1099511627776 = (1132271355367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082P01LogArgument / pow2z q11EdgeS001G009082P01LogK)) = q11EdgeS001G009082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P01LogUp_exact : rup (q11EdgeS001G009082P01LogArgument / pow2z q11EdgeS001G009082P01LogK) = q11EdgeS001G009082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P01LogArgument = N3.frac (25819213229293243353154467194768898643833329) (6268048076784730589577862169972671506250000) := rfl
  have hInt10 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25072192307138922358311448679890686025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25819213229293243353154467194768898643833329 : Int) * 1 * (25072192307138922358311448679890686025000000 : Int) = (25819213229293243353154467194768898643833329 : Int) * 6268048076784730589577862169972671506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P01LogArgument / pow2z q11EdgeS001G009082P01LogK) = N3.frac (25819213229293243353154467194768898643833329) (25072192307138922358311448679890686025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25072192307138922358311448679890686025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132271355368 : Int)-1) * 25072192307138922358311448679890686025000000 < (25819213229293243353154467194768898643833329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9589156660276635393254197093746787055946303 rfl
  have hInt18 : (25819213229293243353154467194768898643833329 : Int) * 1099511627776 ≤ (1132271355368 : Int) * 25072192307138922358311448679890686025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15483035646862286965057251586143898969053696 rfl
  have hBridge19 : (rup (q11EdgeS001G009082P01LogArgument / pow2z q11EdgeS001G009082P01LogK)) = N3.frac (1132271355368) 1099511627776 := root129_rup_cert (1132271355368 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P01LogUp = N3.frac (141533919421) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132271355368 : Int) * 137438953472 = (141533919421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082P01LogArgument / pow2z q11EdgeS001G009082P01LogK)) = q11EdgeS001G009082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P01LogY_exact : logCoordinate q11EdgeS001G009082P01LogDown = q11EdgeS001G009082P01LogY := by
  have hBridge1 : q11EdgeS001G009082P01LogDown = N3.frac (1132271355367) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1132271355367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (32759727591 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082P01LogDown - (1 : Rat)) = N3.frac (32759727591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1132271355367 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2231782983143 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082P01LogDown + (1 : Rat)) = N3.frac (2231782983143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32759727591 : Int) * 1099511627776 * (2231782983143 : Int) = (32759727591 : Int) * 1099511627776 * (2231782983143 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082P01LogDown - (1 : Rat)) / (q11EdgeS001G009082P01LogDown + (1 : Rat))) = N3.frac (32759727591) (2231782983143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082P01LogDown = ((q11EdgeS001G009082P01LogDown - (1 : Rat)) / (q11EdgeS001G009082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082P01LogDown = N3.frac (32759727591) (2231782983143) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt23 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32759727591 : Int) * 2231782983143 = (32759727591 : Int) * 2231782983143 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082P01LogDown = q11EdgeS001G009082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082P01LogH0 : Rat := ((168621715259709360547183531670723866546327518748863007077540947294295485485563010392888278634876599107444093920653807460908884 : Rat) / 168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695)
def q11EdgeS001G009082P01LogH1 : Rat := ((33855913351313477982127308967102038228345195469730363427001081243374999798710522299807183090408299607 : Rat) / 101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165)
def q11EdgeS001G009082P01LogH2 : Rat := ((1359475238725118175270041136501785710707540122808952982816898588614687855264 : Rat) / 6796330039065854588440595712013508047492008654563331656478753379663286606695)
def q11EdgeS001G009082P01LogH3 : Rat := ((38991979189187946558277979930727560583425600775985 : Rat) / 272898112944856012507180141886735910252645082941611)
def q11EdgeS001G009082P01LogH4 : Rat := ((54799066920079879183712468 : Rat) / 493104673100820153993686451)
def q11EdgeS001G009082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P01LogP1 : Rat := ((1073199751836526663281 : Rat) / 4980855283846668222158449)
def q11EdgeS001G009082P01LogP2 : Rat := ((1151757707341982415175836944442043553684961 : Rat) / 24808919358623273864289103807885082750240462085601)
def q11EdgeS001G009082P01LogP3 : Rat := ((1236066085695222431644049895326622471776484549897667017200617041 : Rat) / 123569637073924628880738103854791055408945611901151484663250061448423392849)
def q11EdgeS001G009082P01LogP4 : Rat := ((1326545816421659613791439894162407466416584558568298535306759465352796997682037571521 : Rat) / 615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201)
def q11EdgeS001G009082P01LogP5 : Rat := ((1423648640983507754028310352407870390622965918713329451284406059119157930382349098880491472364738522020401 : Rat) / 3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249)
def q11EdgeS001G009082P01LogP6 : Rat := ((1527859368205908964056215964783141699166904800675579158408435375490582410598860393198834011124455426975051908547920591139595681 : Rat) / 15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801)
theorem q11EdgeS001G009082P01LogH6_exact : hsum (q11EdgeS001G009082P01LogY ^ 2) 6 0 = q11EdgeS001G009082P01LogH6 := by
  have hBridge1 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt2 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge6 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge8 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082P01LogH5_exact : hsum (q11EdgeS001G009082P01LogY ^ 2) 5 1 = q11EdgeS001G009082P01LogH5 := by
  have hBridge1 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt2 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge6 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge8 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1073199751836526663281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4980855283846668222158449 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH6)) = q11EdgeS001G009082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 5 0 q11EdgeS001G009082P01LogH6 q11EdgeS001G009082P01LogH5 q11EdgeS001G009082P01LogH6_exact hBridge32
theorem q11EdgeS001G009082P01LogH4_exact : hsum (q11EdgeS001G009082P01LogY ^ 2) 4 2 = q11EdgeS001G009082P01LogH4 := by
  have hBridge1 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt2 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge6 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge8 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P01LogH4 = N3.frac (54799066920079879183712468) (493104673100820153993686451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54789408122313350443742939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1073199751836526663281 : Int) * (1 : Int) * (54789408122313350443742939 : Int) = (1073199751836526663281 : Int) * 4980855283846668222158449 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH5) = N3.frac (1073199751836526663281) (54789408122313350443742939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54789408122313350443742939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493104673100820153993686451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54789408122313350443742939 + (1073199751836526663281 : Int) * 9) * (493104673100820153993686451 : Int) = (54799066920079879183712468 : Int) * 9 * 54789408122313350443742939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH5)) = N3.frac (54799066920079879183712468) (493104673100820153993686451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493104673100820153993686451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493104673100820153993686451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54799066920079879183712468 : Int) * 493104673100820153993686451 = (54799066920079879183712468 : Int) * 493104673100820153993686451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH5)) = q11EdgeS001G009082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 4 1 q11EdgeS001G009082P01LogH5 q11EdgeS001G009082P01LogH4 q11EdgeS001G009082P01LogH5_exact hBridge32
theorem q11EdgeS001G009082P01LogH3_exact : hsum (q11EdgeS001G009082P01LogY ^ 2) 3 3 = q11EdgeS001G009082P01LogH3 := by
  have hBridge1 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt2 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge6 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge8 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P01LogH3 = N3.frac (38991979189187946558277979930727560583425600775985) (272898112944856012507180141886735910252645082941611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P01LogH4 = N3.frac (54799066920079879183712468) (493104673100820153993686451) := rfl
  have hInt19 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493104673100820153993686451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272898112944856012507180141886735910252645082941611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1073199751836526663281 : Int) * (54799066920079879183712468 : Int) * (272898112944856012507180141886735910252645082941611 : Int) = (6534482779944771537959661193859118762017498612 : Int) * 4980855283846668222158449 * 493104673100820153993686451 := rfl
  have hBridge23 : ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH4) = N3.frac (6534482779944771537959661193859118762017498612) (272898112944856012507180141886735910252645082941611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272898112944856012507180141886735910252645082941611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (272898112944856012507180141886735910252645082941611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 272898112944856012507180141886735910252645082941611 + (6534482779944771537959661193859118762017498612 : Int) * 7) * (272898112944856012507180141886735910252645082941611 : Int) = (38991979189187946558277979930727560583425600775985 : Int) * 7 * 272898112944856012507180141886735910252645082941611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH4)) = N3.frac (38991979189187946558277979930727560583425600775985) (272898112944856012507180141886735910252645082941611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (272898112944856012507180141886735910252645082941611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272898112944856012507180141886735910252645082941611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38991979189187946558277979930727560583425600775985 : Int) * 272898112944856012507180141886735910252645082941611 = (38991979189187946558277979930727560583425600775985 : Int) * 272898112944856012507180141886735910252645082941611 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH4)) = q11EdgeS001G009082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 3 2 q11EdgeS001G009082P01LogH4 q11EdgeS001G009082P01LogH3 q11EdgeS001G009082P01LogH4_exact hBridge32
theorem q11EdgeS001G009082P01LogH2_exact : hsum (q11EdgeS001G009082P01LogY ^ 2) 2 4 = q11EdgeS001G009082P01LogH2 := by
  have hBridge1 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt2 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge6 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge8 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P01LogH2 = N3.frac (1359475238725118175270041136501785710707540122808952982816898588614687855264) (6796330039065854588440595712013508047492008654563331656478753379663286606695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P01LogH3 = N3.frac (38991979189187946558277979930727560583425600775985) (272898112944856012507180141886735910252645082941611) := rfl
  have hInt19 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272898112944856012507180141886735910252645082941611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1359266007813170917688119142402701609498401730912666331295750675932657321339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1073199751836526663281 : Int) * (38991979189187946558277979930727560583425600775985 : Int) * (1359266007813170917688119142402701609498401730912666331295750675932657321339 : Int) = (41846182389451516384398819816820241827678379257330304229582536406106785 : Int) * 4980855283846668222158449 * 272898112944856012507180141886735910252645082941611 := rfl
  have hBridge23 : ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH3) = N3.frac (41846182389451516384398819816820241827678379257330304229582536406106785) (1359266007813170917688119142402701609498401730912666331295750675932657321339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1359266007813170917688119142402701609498401730912666331295750675932657321339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6796330039065854588440595712013508047492008654563331656478753379663286606695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1359266007813170917688119142402701609498401730912666331295750675932657321339 + (41846182389451516384398819816820241827678379257330304229582536406106785 : Int) * 5) * (6796330039065854588440595712013508047492008654563331656478753379663286606695 : Int) = (1359475238725118175270041136501785710707540122808952982816898588614687855264 : Int) * 5 * 1359266007813170917688119142402701609498401730912666331295750675932657321339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH3)) = N3.frac (1359475238725118175270041136501785710707540122808952982816898588614687855264) (6796330039065854588440595712013508047492008654563331656478753379663286606695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6796330039065854588440595712013508047492008654563331656478753379663286606695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6796330039065854588440595712013508047492008654563331656478753379663286606695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1359475238725118175270041136501785710707540122808952982816898588614687855264 : Int) * 6796330039065854588440595712013508047492008654563331656478753379663286606695 = (1359475238725118175270041136501785710707540122808952982816898588614687855264 : Int) * 6796330039065854588440595712013508047492008654563331656478753379663286606695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH3)) = q11EdgeS001G009082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 2 3 q11EdgeS001G009082P01LogH3 q11EdgeS001G009082P01LogH2 q11EdgeS001G009082P01LogH3_exact hBridge32
theorem q11EdgeS001G009082P01LogH1_exact : hsum (q11EdgeS001G009082P01LogY ^ 2) 1 5 = q11EdgeS001G009082P01LogH1 := by
  have hBridge1 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt2 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge6 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge8 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P01LogH1 = N3.frac (33855913351313477982127308967102038228345195469730363427001081243374999798710522299807183090408299607) (101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P01LogH2 = N3.frac (1359475238725118175270041136501785710707540122808952982816898588614687855264) (6796330039065854588440595712013508047492008654563331656478753379663286606695) := rfl
  have hInt19 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6796330039065854588440595712013508047492008654563331656478753379663286606695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33851536385846994883122081227515114643508711055889071402638149427644072098473341743906137045834216055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1073199751836526663281 : Int) * (1359475238725118175270041136501785710707540122808952982816898588614687855264 : Int) * (33851536385846994883122081227515114643508711055889071402638149427644072098473341743906137045834216055 : Int) = (1458988488827699668409246528974528278828137947097341454310605243642566745726851967015348191361184 : Int) * 4980855283846668222158449 * 6796330039065854588440595712013508047492008654563331656478753379663286606695 := rfl
  have hBridge23 : ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH2) = N3.frac (1458988488827699668409246528974528278828137947097341454310605243642566745726851967015348191361184) (33851536385846994883122081227515114643508711055889071402638149427644072098473341743906137045834216055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33851536385846994883122081227515114643508711055889071402638149427644072098473341743906137045834216055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33851536385846994883122081227515114643508711055889071402638149427644072098473341743906137045834216055 + (1458988488827699668409246528974528278828137947097341454310605243642566745726851967015348191361184 : Int) * 3) * (101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165 : Int) = (33855913351313477982127308967102038228345195469730363427001081243374999798710522299807183090408299607 : Int) * 3 * 33851536385846994883122081227515114643508711055889071402638149427644072098473341743906137045834216055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH2)) = N3.frac (33855913351313477982127308967102038228345195469730363427001081243374999798710522299807183090408299607) (101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33855913351313477982127308967102038228345195469730363427001081243374999798710522299807183090408299607 : Int) * 101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165 = (33855913351313477982127308967102038228345195469730363427001081243374999798710522299807183090408299607 : Int) * 101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH2)) = q11EdgeS001G009082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 1 4 q11EdgeS001G009082P01LogH2 q11EdgeS001G009082P01LogH1 q11EdgeS001G009082P01LogH2_exact hBridge32
theorem q11EdgeS001G009082P01LogH0_exact : hsum (q11EdgeS001G009082P01LogY ^ 2) 0 6 = q11EdgeS001G009082P01LogH0 := by
  have hBridge1 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt2 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge6 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge8 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P01LogH0 = N3.frac (168621715259709360547183531670723866546327518748863007077540947294295485485563010392888278634876599107444093920653807460908884) (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P01LogH1 = N3.frac (33855913351313477982127308967102038228345195469730363427001081243374999798710522299807183090408299607) (101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165) := rfl
  have hInt19 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1073199751836526663281 : Int) * (33855913351313477982127308967102038228345195469730363427001081243374999798710522299807183090408299607 : Int) * (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 : Int) = (12111385935609524773822644162941997780883387853190888395846108473827170298833621973954125368840014268953632827717551210189 : Int) * 4980855283846668222158449 * 101554609157540984649366243682545343930526133167667214207914448282932216295420025231718411137502648165 := rfl
  have hBridge23 : ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH1) = N3.frac (12111385935609524773822644162941997780883387853190888395846108473827170298833621973954125368840014268953632827717551210189) (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 + (12111385935609524773822644162941997780883387853190888395846108473827170298833621973954125368840014268953632827717551210189 : Int) * 1) * (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 : Int) = (168621715259709360547183531670723866546327518748863007077540947294295485485563010392888278634876599107444093920653807460908884 : Int) * 1 * 168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH1)) = N3.frac (168621715259709360547183531670723866546327518748863007077540947294295485485563010392888278634876599107444093920653807460908884) (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168621715259709360547183531670723866546327518748863007077540947294295485485563010392888278634876599107444093920653807460908884 : Int) * 168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 = (168621715259709360547183531670723866546327518748863007077540947294295485485563010392888278634876599107444093920653807460908884 : Int) * 168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P01LogY ^ 2) * q11EdgeS001G009082P01LogH1)) = q11EdgeS001G009082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 0 5 q11EdgeS001G009082P01LogH1 q11EdgeS001G009082P01LogH0 q11EdgeS001G009082P01LogH1_exact hBridge32
theorem q11EdgeS001G009082P01LogP0_exact : (q11EdgeS001G009082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P01LogP0 := by
  have hBridge1 : q11EdgeS001G009082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082P01LogP1_exact : (q11EdgeS001G009082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P01LogP1 := by
  have hBridge1 : q11EdgeS001G009082P01LogP1 = N3.frac (1073199751836526663281) (4980855283846668222158449) := rfl
  have hBridge2 : q11EdgeS001G009082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt4 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge8 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge10 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1073199751836526663281 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 1 * 4980855283846668222158449 := rfl
  have hBridge15 : (q11EdgeS001G009082P01LogP0 * (q11EdgeS001G009082P01LogY ^ 2)) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1073199751836526663281 : Int) * 4980855283846668222158449 = (1073199751836526663281 : Int) * 4980855283846668222158449 := rfl
  have hBridge19 : (q11EdgeS001G009082P01LogP0 * (q11EdgeS001G009082P01LogY ^ 2)) = q11EdgeS001G009082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 0 q11EdgeS001G009082P01LogP0 q11EdgeS001G009082P01LogP1 q11EdgeS001G009082P01LogP0_exact hBridge19
theorem q11EdgeS001G009082P01LogP2_exact : (q11EdgeS001G009082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P01LogP2 := by
  have hBridge1 : q11EdgeS001G009082P01LogP2 = N3.frac (1151757707341982415175836944442043553684961) (24808919358623273864289103807885082750240462085601) := rfl
  have hBridge2 : q11EdgeS001G009082P01LogP1 = N3.frac (1073199751836526663281) (4980855283846668222158449) := rfl
  have hBridge3 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt4 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge8 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge10 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge9.trans hBridge8
  have hInt11 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24808919358623273864289103807885082750240462085601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1073199751836526663281 : Int) * (1073199751836526663281 : Int) * (24808919358623273864289103807885082750240462085601 : Int) = (1151757707341982415175836944442043553684961 : Int) * 4980855283846668222158449 * 4980855283846668222158449 := rfl
  have hBridge15 : (q11EdgeS001G009082P01LogP1 * (q11EdgeS001G009082P01LogY ^ 2)) = N3.frac (1151757707341982415175836944442043553684961) (24808919358623273864289103807885082750240462085601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24808919358623273864289103807885082750240462085601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24808919358623273864289103807885082750240462085601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1151757707341982415175836944442043553684961 : Int) * 24808919358623273864289103807885082750240462085601 = (1151757707341982415175836944442043553684961 : Int) * 24808919358623273864289103807885082750240462085601 := rfl
  have hBridge19 : (q11EdgeS001G009082P01LogP1 * (q11EdgeS001G009082P01LogY ^ 2)) = q11EdgeS001G009082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 1 q11EdgeS001G009082P01LogP1 q11EdgeS001G009082P01LogP2 q11EdgeS001G009082P01LogP1_exact hBridge19
theorem q11EdgeS001G009082P01LogP3_exact : (q11EdgeS001G009082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P01LogP3 := by
  have hBridge1 : q11EdgeS001G009082P01LogP3 = N3.frac (1236066085695222431644049895326622471776484549897667017200617041) (123569637073924628880738103854791055408945611901151484663250061448423392849) := rfl
  have hBridge2 : q11EdgeS001G009082P01LogP2 = N3.frac (1151757707341982415175836944442043553684961) (24808919358623273864289103807885082750240462085601) := rfl
  have hBridge3 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt4 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge8 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge10 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge9.trans hBridge8
  have hInt11 : (24808919358623273864289103807885082750240462085601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123569637073924628880738103854791055408945611901151484663250061448423392849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1151757707341982415175836944442043553684961 : Int) * (1073199751836526663281 : Int) * (123569637073924628880738103854791055408945611901151484663250061448423392849 : Int) = (1236066085695222431644049895326622471776484549897667017200617041 : Int) * 24808919358623273864289103807885082750240462085601 * 4980855283846668222158449 := rfl
  have hBridge15 : (q11EdgeS001G009082P01LogP2 * (q11EdgeS001G009082P01LogY ^ 2)) = N3.frac (1236066085695222431644049895326622471776484549897667017200617041) (123569637073924628880738103854791055408945611901151484663250061448423392849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123569637073924628880738103854791055408945611901151484663250061448423392849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123569637073924628880738103854791055408945611901151484663250061448423392849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1236066085695222431644049895326622471776484549897667017200617041 : Int) * 123569637073924628880738103854791055408945611901151484663250061448423392849 = (1236066085695222431644049895326622471776484549897667017200617041 : Int) * 123569637073924628880738103854791055408945611901151484663250061448423392849 := rfl
  have hBridge19 : (q11EdgeS001G009082P01LogP2 * (q11EdgeS001G009082P01LogY ^ 2)) = q11EdgeS001G009082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 2 q11EdgeS001G009082P01LogP2 q11EdgeS001G009082P01LogP3 q11EdgeS001G009082P01LogP2_exact hBridge19
theorem q11EdgeS001G009082P01LogP4_exact : (q11EdgeS001G009082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P01LogP4 := by
  have hBridge1 : q11EdgeS001G009082P01LogP4 = N3.frac (1326545816421659613791439894162407466416584558568298535306759465352796997682037571521) (615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201) := rfl
  have hBridge2 : q11EdgeS001G009082P01LogP3 = N3.frac (1236066085695222431644049895326622471776484549897667017200617041) (123569637073924628880738103854791055408945611901151484663250061448423392849) := rfl
  have hBridge3 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt4 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge8 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge10 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge9.trans hBridge8
  have hInt11 : (123569637073924628880738103854791055408945611901151484663250061448423392849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1236066085695222431644049895326622471776484549897667017200617041 : Int) * (1073199751836526663281 : Int) * (615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201 : Int) = (1326545816421659613791439894162407466416584558568298535306759465352796997682037571521 : Int) * 123569637073924628880738103854791055408945611901151484663250061448423392849 * 4980855283846668222158449 := rfl
  have hBridge15 : (q11EdgeS001G009082P01LogP3 * (q11EdgeS001G009082P01LogY ^ 2)) = N3.frac (1326545816421659613791439894162407466416584558568298535306759465352796997682037571521) (615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326545816421659613791439894162407466416584558568298535306759465352796997682037571521 : Int) * 615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201 = (1326545816421659613791439894162407466416584558568298535306759465352796997682037571521 : Int) * 615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201 := rfl
  have hBridge19 : (q11EdgeS001G009082P01LogP3 * (q11EdgeS001G009082P01LogY ^ 2)) = q11EdgeS001G009082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 3 q11EdgeS001G009082P01LogP3 q11EdgeS001G009082P01LogP4 q11EdgeS001G009082P01LogP3_exact hBridge19
theorem q11EdgeS001G009082P01LogP5_exact : (q11EdgeS001G009082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P01LogP5 := by
  have hBridge1 : q11EdgeS001G009082P01LogP5 = N3.frac (1423648640983507754028310352407870390622965918713329451284406059119157930382349098880491472364738522020401) (3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249) := rfl
  have hBridge2 : q11EdgeS001G009082P01LogP4 = N3.frac (1326545816421659613791439894162407466416584558568298535306759465352796997682037571521) (615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201) := rfl
  have hBridge3 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt4 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge8 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge10 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge9.trans hBridge8
  have hInt11 : (615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1326545816421659613791439894162407466416584558568298535306759465352796997682037571521 : Int) * (1073199751836526663281 : Int) * (3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249 : Int) = (1423648640983507754028310352407870390622965918713329451284406059119157930382349098880491472364738522020401 : Int) * 615482479742672634238583295045729357154703837379801298229784535048074038154060758980111582651531201 * 4980855283846668222158449 := rfl
  have hBridge15 : (q11EdgeS001G009082P01LogP4 * (q11EdgeS001G009082P01LogY ^ 2)) = N3.frac (1423648640983507754028310352407870390622965918713329451284406059119157930382349098880491472364738522020401) (3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1423648640983507754028310352407870390622965918713329451284406059119157930382349098880491472364738522020401 : Int) * 3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249 = (1423648640983507754028310352407870390622965918713329451284406059119157930382349098880491472364738522020401 : Int) * 3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249 := rfl
  have hBridge19 : (q11EdgeS001G009082P01LogP4 * (q11EdgeS001G009082P01LogY ^ 2)) = q11EdgeS001G009082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 4 q11EdgeS001G009082P01LogP4 q11EdgeS001G009082P01LogP5 q11EdgeS001G009082P01LogP4_exact hBridge19
theorem q11EdgeS001G009082P01LogP6_exact : (q11EdgeS001G009082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P01LogP6 := by
  have hBridge1 : q11EdgeS001G009082P01LogP6 = N3.frac (1527859368205908964056215964783141699166904800675579158408435375490582410598860393198834011124455426975051908547920591139595681) (15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801) := rfl
  have hBridge2 : q11EdgeS001G009082P01LogP5 = N3.frac (1423648640983507754028310352407870390622965918713329451284406059119157930382349098880491472364738522020401) (3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249) := rfl
  have hBridge3 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hInt4 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge8 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge10 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge9.trans hBridge8
  have hInt11 : (3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1423648640983507754028310352407870390622965918713329451284406059119157930382349098880491472364738522020401 : Int) * (1073199751836526663281 : Int) * (15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801 : Int) = (1527859368205908964056215964783141699166904800675579158408435375490582410598860393198834011124455426975051908547920591139595681 : Int) * 3065629161341340927680176527755653173609938824745633021620820021560393787550257759471169536536504710785002550687747089267249 * 4980855283846668222158449 := rfl
  have hBridge15 : (q11EdgeS001G009082P01LogP5 * (q11EdgeS001G009082P01LogY ^ 2)) = N3.frac (1527859368205908964056215964783141699166904800675579158408435375490582410598860393198834011124455426975051908547920591139595681) (15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1527859368205908964056215964783141699166904800675579158408435375490582410598860393198834011124455426975051908547920591139595681 : Int) * 15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801 = (1527859368205908964056215964783141699166904800675579158408435375490582410598860393198834011124455426975051908547920591139595681 : Int) * 15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801 := rfl
  have hBridge19 : (q11EdgeS001G009082P01LogP5 * (q11EdgeS001G009082P01LogY ^ 2)) = q11EdgeS001G009082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01LogY ^ 2) 5 q11EdgeS001G009082P01LogP5 q11EdgeS001G009082P01LogP6 q11EdgeS001G009082P01LogP5_exact hBridge19
def q11EdgeS001G009082P01LogPositive : QI := ⟨((778263972383 : Rat) / 549755813888), ((24320749137 : Rat) / 17179869184)⟩
theorem q11EdgeS001G009082P01LogPositive_exact : logPos q11EdgeS001G009082P01LogArgument q11EdgeS001G009082P01LogK = q11EdgeS001G009082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082P01LogArgument q11EdgeS001G009082P01LogK q11EdgeS001G009082P01LogDown q11EdgeS001G009082P01LogUp q11EdgeS001G009082P01LogY q11EdgeS001G009082P01LogH0 q11EdgeS001G009082P01LogP6 q11EdgeS001G009082P01LogPositive
    q11EdgeS001G009082P01LogDown_exact q11EdgeS001G009082P01LogUp_exact q11EdgeS001G009082P01LogY_exact q11EdgeS001G009082P01LogH0_exact q11EdgeS001G009082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P01LogDown = N3.frac (1132271355367) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082P01LogUp = N3.frac (141533919421) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G009082P01LogY = N3.frac (32759727591) (2231782983143) := rfl
  have hBridge7 : q11EdgeS001G009082P01LogH0 = N3.frac (168621715259709360547183531670723866546327518748863007077540947294295485485563010392888278634876599107444093920653807460908884) (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695) := rfl
  have hBridge8 : q11EdgeS001G009082P01LogP6 = N3.frac (1527859368205908964056215964783141699166904800675579158408435375490582410598860393198834011124455426975051908547920591139595681) (15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1132271355367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132271355366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2231782983143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231782983142 rfl
  have hInt15 : (0 : Int) * 2231782983143 ≤ (32759727591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32759727591 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G009082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32759727591 : Int) * (168621715259709360547183531670723866546327518748863007077540947294295485485563010392888278634876599107444093920653807460908884 : Int) * (376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385 : Int) = (5524001457835246469358535199814234977839927495679697252837346447509208612768138583736921891775462738660382257102437901036338421111818444 : Int) * 2231782983143 * 168609603873773751022409709026560924548546635361009816189145101185821658315264176770914324509507759093175140287826089909698695 := rfl
  have hBridge21 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogH0) = N3.frac (5524001457835246469358535199814234977839927495679697252837346447509208612768138583736921891775462738660382257102437901036338421111818444) (376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5524001457835246469358535199814234977839927495679697252837346447509208612768138583736921891775462738660382257102437901036338421111818444 : Int) * (376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385 : Int) = (11048002915670492938717070399628469955679854991359394505674692895018417225536277167473843783550925477320764514204875802072676842223636888 : Int) * 1 * 376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogH0)) = N3.frac (11048002915670492938717070399628469955679854991359394505674692895018417225536277167473843783550925477320764514204875802072676842223636888) (376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34078110291912757607277386074368900527969465428829334326857655099917276043597404885199752245925236141103645225282132101038147822970628607531378086398640017545543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32759727591 : Int) * (1527859368205908964056215964783141699166904800675579158408435375490582410598860393198834011124455426975051908547920591139595681 : Int) * (34078110291912757607277386074368900527969465428829334326857655099917276043597404885199752245925236141103645225282132101038147822970628607531378086398640017545543 : Int) = (50052256699782944059026645416560971453860672912762125995617380017599277757154777656232951303263023385924293677114522935232842763440134471 : Int) * 2231782983143 * 15269455206581448117769898325964521016941788790136437082900790536703569352759418574594963380343220574558240855231175341720082354935966832208584336801 := rfl
  have hBridge31 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) = N3.frac (50052256699782944059026645416560971453860672912762125995617380017599277757154777656232951303263023385924293677114522935232842763440134471) (34078110291912757607277386074368900527969465428829334326857655099917276043597404885199752245925236141103645225282132101038147822970628607531378086398640017545543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2231782983143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (32759727591 : Int) * (32759727591 : Int) * (4980855283846668222158449 : Int) = (1073199751836526663281 : Int) * 2231782983143 * 2231782983143 := rfl
  have hBridge36 : (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) = N3.frac (1073199751836526663281) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G009082P01LogY ^ 2) = (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogY) := pow_two q11EdgeS001G009082P01LogY
  have hBridge38 : (q11EdgeS001G009082P01LogY ^ 2) = N3.frac (1073199751836526663281) (4980855283846668222158449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4980855283846668222158449 - (1073199751836526663281 : Int) * 1) * (4980855283846668222158449 : Int) = (4979782084094831695495168 : Int) * 1 * 4980855283846668222158449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2)) = N3.frac (4979782084094831695495168) (4980855283846668222158449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34078110291912757607277386074368900527969465428829334326857655099917276043597404885199752245925236141103645225282132101038147822970628607531378086398640017545543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4980855283846668222158449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34070767653465311315947139147200171326679265589009665735950217407558266498953484633422858890666735968765959041218093293459229452082714909503247740300890499710976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4979782084094831695495168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50052256699782944059026645416560971453860672912762125995617380017599277757154777656232951303263023385924293677114522935232842763440134471 : Int) * 4980855283846668222158449 * (34070767653465311315947139147200171326679265589009665735950217407558266498953484633422858890666735968765959041218093293459229452082714909503247740300890499710976 : Int) = (50052256699782944059026645416560971453860672912762125995617380017599277757154777656232951303263023385924293677114522935232842763440134471 : Int) * 34078110291912757607277386074368900527969465428829334326857655099917276043597404885199752245925236141103645225282132101038147822970628607531378086398640017545543 * (4979782084094831695495168 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) / ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2))) = N3.frac (50052256699782944059026645416560971453860672912762125995617380017599277757154777656232951303263023385924293677114522935232842763440134471) (34070767653465311315947139147200171326679265589009665735950217407558266498953484633422858890666735968765959041218093293459229452082714909503247740300890499710976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34070767653465311315947139147200171326679265589009665735950217407558266498953484633422858890666735968765959041218093293459229452082714909503247740300890499710976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17035383826732655657973569573600085663339632794504832867975108703779133249476742316711429445333367984382979520609046646729614726041357454751623870150445249855488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (50052256699782944059026645416560971453860672912762125995617380017599277757154777656232951303263023385924293677114522935232842763440134471 : Int) * (17035383826732655657973569573600085663339632794504832867975108703779133249476742316711429445333367984382979520609046646729614726041357454751623870150445249855488 : Int) = (50052256699782944059026645416560971453860672912762125995617380017599277757154777656232951303263023385924293677114522935232842763440134471 : Int) * 1 * 34070767653465311315947139147200171326679265589009665735950217407558266498953484633422858890666735968765959041218093293459229452082714909503247740300890499710976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) / ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2)))) = N3.frac (50052256699782944059026645416560971453860672912762125995617380017599277757154777656232951303263023385924293677114522935232842763440134471) (17035383826732655657973569573600085663339632794504832867975108703779133249476742316711429445333367984382979520609046646729614726041357454751623870150445249855488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G009082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G009082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G009082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G009082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((141533919421 : Int) * 1099511627776 - (1132271355367 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G009082P01LogUp - q11EdgeS001G009082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132271355367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1132271355367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1132271355367 : Int) = (1 : Int) * 1099511627776 * (1132271355367 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G009082P01LogUp - q11EdgeS001G009082P01LogDown) / q11EdgeS001G009082P01LogDown) = N3.frac (1) (1132271355367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17035383826732655657973569573600085663339632794504832867975108703779133249476742316711429445333367984382979520609046646729614726041357454751623870150445249855488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11048002915670492938717070399628469955679854991359394505674692895018417225536277167473843783550925477320764514204875802072676842223636888 : Int) * 17035383826732655657973569573600085663339632794504832867975108703779133249476742316711429445333367984382979520609046646729614726041357454751623870150445249855488 - (50052256699782944059026645416560971453860672912762125995617380017599277757154777656232951303263023385924293677114522935232842763440134471 : Int) * 376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385) * (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 : Int) = (27508323492241692215997431893705198188345036243245295797392925754151335010164001155998930479952038167330970742411700958183031402533657748978538640529890287882687 : Int) * 376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385 * 17035383826732655657973569573600085663339632794504832867975108703779133249476742316711429445333367984382979520609046646729614726041357454751623870150445249855488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) / ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2))))) = N3.frac (27508323492241692215997431893705198188345036243245295797392925754151335010164001155998930479952038167330970742411700958183031402533657748978538640529890287882687) (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G009082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((27508323492241692215997431893705198188345036243245295797392925754151335010164001155998930479952038167330970742411700958183031402533657748978538640529890287882687 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840) * (89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000 : Int) = (126494544325869295963342979786449077049476625395466898090448379286742059602962328780018451317265148406149900404032467198021082868892864787460594056280806531608390632094745759631 : Int) * 936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) / ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2))))) + ((q11EdgeS001G009082P01LogK : Rat) * L2.lo)) = N3.frac (126494544325869295963342979786449077049476625395466898090448379286742059602962328780018451317265148406149900404032467198021082868892864787460594056280806531608390632094745759631) (89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17035383826732655657973569573600085663339632794504832867975108703779133249476742316711429445333367984382979520609046646729614726041357454751623870150445249855488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11048002915670492938717070399628469955679854991359394505674692895018417225536277167473843783550925477320764514204875802072676842223636888 : Int) * 17035383826732655657973569573600085663339632794504832867975108703779133249476742316711429445333367984382979520609046646729614726041357454751623870150445249855488 + (50052256699782944059026645416560971453860672912762125995617380017599277757154777656232951303263023385924293677114522935232842763440134471 : Int) * 376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385) * (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 : Int) = (27508323492241692216002937641942174312191529174241117504252850428171738844023519067800866400505325192873156367055059890755483074838140346501414253233868702674497 : Int) * 376300044719970310877842486655664754810991550391049938323516349859377647370419536005913256069499986855471399083332034585052685015394098385 * 17035383826732655657973569573600085663339632794504832867975108703779133249476742316711429445333367984382979520609046646729614726041357454751623870150445249855488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) / ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2))))) = N3.frac (27508323492241692216002937641942174312191529174241117504252850428171738844023519067800866400505325192873156367055059890755483074838140346501414253233868702674497) (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132271355367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((27508323492241692216002937641942174312191529174241117504252850428171738844023519067800866400505325192873156367055059890755483074838140346501414253233868702674497 : Int) * 1132271355367 + (1 : Int) * 936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840) * (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 : Int) = (27508323493069184765407409943157553016178932200188287997826940922227326576691587519317985020637109844358020851722799814071336114071134759341404990700739188158017 : Int) * 936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 * 1132271355367 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) / ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2))))) + ((q11EdgeS001G009082P01LogUp - q11EdgeS001G009082P01LogDown) / q11EdgeS001G009082P01LogDown)) = N3.frac (27508323493069184765407409943157553016178932200188287997826940922227326576691587519317985020637109844358020851722799814071336114071134759341404990700739188158017) (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G009082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((27508323493069184765407409943157553016178932200188287997826940922227326576691587519317985020637109844358020851722799814071336114071134759341404990700739188158017 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840) * (89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000 : Int) = (126494544325948211802660670661539957152608013927155493063383233295938486298023521132383445289864894474328583432091260202454756008350993920828430433428042232244110754023585345649 : Int) * 936946110470296061188546326548004711483679803697765807738630978707852328721220827419128619493335239141063873633497565570128809932274660011339312858274488742051840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) / ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2))))) + ((q11EdgeS001G009082P01LogUp - q11EdgeS001G009082P01LogDown) / q11EdgeS001G009082P01LogDown)) + ((q11EdgeS001G009082P01LogK : Rat) * L2.hi)) = N3.frac (126494544325948211802660670661539957152608013927155493063383233295938486298023521132383445289864894474328583432091260202454756008350993920828430433428042232244110754023585345649) (89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556527944766 : Int) * 89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000 ≤ (126494544325869295963342979786449077049476625395466898090448379286742059602962328780018451317265148406149900404032467198021082868892864787460594056280806531608390632094745759631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53381283564528142684626736786393365098580797232100636347414889086282698781760106150520393179694066603409159419747975610724820111855711472707400414481157130163458828754439110656 rfl
  have hInt114 : (126494544325869295963342979786449077049476625395466898090448379286742059602962328780018451317265148406149900404032467198021082868892864787460594056280806531608390632094745759631 : Int) * 1099511627776 < ((1556527944766 : Int)+1) * 89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35972860576697296500377147199889432856329462367371963420139487392661348070468137431168356085341108638162636390331366808911792773836375701835914791881995253836541171245560889343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) / ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2))))) + ((q11EdgeS001G009082P01LogK : Rat) * L2.lo))) = N3.frac (1556527944766) 1099511627776 := root129_rdn_cert (1556527944766 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556527944768 : Int)-1) * 89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000 < (126494544325948211802660670661539957152608013927155493063383233295938486298023521132383445289864894474328583432091260202454756008350993920828430433428042232244110754023585345649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50796022368806258764378326926554326419696154258600032236343301816730235205808948662407185862058543166705541344378171783424025251041596298547857632838474018099064890191589146623 rfl
  have hInt118 : (126494544325948211802660670661539957152608013927155493063383233295938486298023521132383445289864894474328583432091260202454756008350993920828430433428042232244110754023585345649 : Int) * 1099511627776 ≤ (1556527944768 : Int) * 89354144141225439185003883986282797954910259599472599767554376478944046852228243581688749265035175241571795810079342419636612885692087174543315206363152384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38558121772419180420625557059728471535214105340872567531211074662213811646419294919281563402976632074866254465701170636212587634650490875995457573524678365900935109808410853376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) / ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2))))) + ((q11EdgeS001G009082P01LogUp - q11EdgeS001G009082P01LogDown) / q11EdgeS001G009082P01LogDown)) + ((q11EdgeS001G009082P01LogK : Rat) * L2.hi))) = N3.frac (1556527944768) 1099511627776 := root129_rup_cert (1556527944768 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G009082P01LogPositive.lo = N3.frac (778263972383) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G009082P01LogPositive.hi = N3.frac (24320749137) (17179869184) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556527944766 : Int) * 549755813888 = (778263972383 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) / ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2))))) + ((q11EdgeS001G009082P01LogK : Rat) * L2.lo))) = q11EdgeS001G009082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556527944768 : Int) * 17179869184 = (24320749137 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P01LogY * q11EdgeS001G009082P01LogP6) / ((1 : Rat) - (q11EdgeS001G009082P01LogY ^ 2))))) + ((q11EdgeS001G009082P01LogUp - q11EdgeS001G009082P01LogDown) / q11EdgeS001G009082P01LogDown)) + ((q11EdgeS001G009082P01LogK : Rat) * L2.hi))) = q11EdgeS001G009082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G009082P01LogValue : QI := ⟨((778263972383 : Rat) / 549755813888), ((24320749137 : Rat) / 17179869184)⟩
theorem q11EdgeS001G009082P01LogValue_exact : logI q11EdgeS001G009082P01LogArgument = q11EdgeS001G009082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082P01LogArgument q11EdgeS001G009082P01LogK q11EdgeS001G009082P01LogPositive q11EdgeS001G009082P01LogValue q11EdgeS001G009082P01LogK_exact q11EdgeS001G009082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P01LogArgument = N3.frac (25819213229293243353154467194768898643833329) (6268048076784730589577862169972671506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6268048076784730589577862169972671506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6268048076784730589577862169972671506249999 rfl
  have hInt7 : (0 : Int) * 6268048076784730589577862169972671506250000 < (25819213229293243353154467194768898643833329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25819213229293243353154467194768898643833328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P01LogPositive.lo = N3.frac (778263972383) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G009082P01LogPositive.hi = N3.frac (24320749137) (17179869184) := rfl
  have hBridge11 : q11EdgeS001G009082P01LogValue.lo = N3.frac (778263972383) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G009082P01LogValue.hi = N3.frac (24320749137) (17179869184) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (778263972383 : Int) * 549755813888 = (778263972383 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G009082P01LogPositive.lo = q11EdgeS001G009082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24320749137 : Int) * 17179869184 = (24320749137 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS001G009082P01LogPositive.hi = q11EdgeS001G009082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082P01AtanMagnitude : Rat := ((5076605596642133686823 : Rat) / 217459985825000000000)
def q11EdgeS001G009082P01AtanReduced : Rat := ((217459985825000000000 : Rat) / 5076605596642133686823)
def q11EdgeS001G009082P01AtanRatio : Rat := ((217459985825000000000 : Rat) / 5076605596642133686823)
def q11EdgeS001G009082P01AtanDown : Rat := ((47098357049 : Rat) / 1099511627776)
def q11EdgeS001G009082P01AtanUp : Rat := ((23549178525 : Rat) / 549755813888)
def q11EdgeS001G009082P01AtanIndex : Nat := 0
theorem q11EdgeS001G009082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082P01AtanArgument = q11EdgeS001G009082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082P01AtanArgument = N3.frac (5076605596642133686823) (217459985825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (217459985825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217459985824999999999 rfl
  have hInt5 : (0 : Int) * 217459985825000000000 ≤ (5076605596642133686823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076605596642133686823 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082P01AtanMagnitude = N3.frac (5076605596642133686823) (217459985825000000000) := rfl
  have hInt8 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5076605596642133686823 : Int) * 217459985825000000000 = (5076605596642133686823 : Int) * 217459985825000000000 := rfl
  have hBridge11 : q11EdgeS001G009082P01AtanArgument = q11EdgeS001G009082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082P01AtanMagnitude = q11EdgeS001G009082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G009082P01AtanMagnitude = N3.frac (5076605596642133686823) (217459985825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (217459985825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217459985824999999999 rfl
  have hInt5 : (1 : Int) * 217459985825000000000 < (5076605596642133686823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4859145610817133686822 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5076605596642133686823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5076605596642133686823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 217459985825000000000 * (5076605596642133686823 : Int) = (217459985825000000000 : Int) * 1 * (5076605596642133686823 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082P01AtanMagnitude) = N3.frac (217459985825000000000) (5076605596642133686823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082P01AtanReduced = N3.frac (217459985825000000000) (5076605596642133686823) := rfl
  have hInt14 : (5076605596642133686823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5076605596642133686823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (217459985825000000000 : Int) * 5076605596642133686823 = (217459985825000000000 : Int) * 5076605596642133686823 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082P01AtanMagnitude) = q11EdgeS001G009082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082P01AtanIndex_exact : atIdx q11EdgeS001G009082P01AtanReduced = q11EdgeS001G009082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G009082P01AtanReduced = N3.frac (217459985825000000000) (5076605596642133686823) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5076605596642133686823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5076605596642133686822 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (217459985825000000000 : Int) * 8 < (1 : Int) * 5076605596642133686823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3336925710042133686822 rfl
  have hBridge13 : q11EdgeS001G009082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082P01AtanIndex]
theorem q11EdgeS001G009082P01AtanRatio_exact : (q11EdgeS001G009082P01AtanReduced - (q11EdgeS001G009082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082P01AtanReduced * ((q11EdgeS001G009082P01AtanIndex : Rat) / 4)) = q11EdgeS001G009082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G009082P01AtanReduced = N3.frac (217459985825000000000) (5076605596642133686823) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5076605596642133686823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5076605596642133686823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((217459985825000000000 : Int) * 1 - (0 : Int) * 5076605596642133686823) * (5076605596642133686823 : Int) = (217459985825000000000 : Int) * 5076605596642133686823 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082P01AtanReduced - ((q11EdgeS001G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (217459985825000000000) (5076605596642133686823) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5076605596642133686823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217459985825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5076605596642133686823 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082P01AtanReduced * ((q11EdgeS001G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082P01AtanReduced * ((q11EdgeS001G009082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5076605596642133686823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5076605596642133686823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (217459985825000000000 : Int) * 1 * (5076605596642133686823 : Int) = (217459985825000000000 : Int) * 5076605596642133686823 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P01AtanReduced - ((q11EdgeS001G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P01AtanReduced * ((q11EdgeS001G009082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (217459985825000000000) (5076605596642133686823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082P01AtanRatio = N3.frac (217459985825000000000) (5076605596642133686823) := rfl
  have hInt35 : (5076605596642133686823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5076605596642133686823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (217459985825000000000 : Int) * 5076605596642133686823 = (217459985825000000000 : Int) * 5076605596642133686823 := rfl
  have hBridge38 : ((q11EdgeS001G009082P01AtanReduced - ((q11EdgeS001G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P01AtanReduced * ((q11EdgeS001G009082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082P01AtanDown_exact : rdn q11EdgeS001G009082P01AtanRatio = q11EdgeS001G009082P01AtanDown := by
  have hBridge1 : q11EdgeS001G009082P01AtanRatio = N3.frac (217459985825000000000) (5076605596642133686823) := rfl
  have hInt2 : 0 < (5076605596642133686823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47098357049 : Int) * 5076605596642133686823 ≤ (217459985825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2988748416019599534673 rfl
  have hInt4 : (217459985825000000000 : Int) * 1099511627776 < ((47098357049 : Int)+1) * 5076605596642133686823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2087857180622534152149 rfl
  have hBridge5 : (rdn q11EdgeS001G009082P01AtanRatio) = N3.frac (47098357049) 1099511627776 := root129_rdn_cert (47098357049 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47098357049 : Int) * 1099511627776 = (47098357049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082P01AtanRatio) = q11EdgeS001G009082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082P01AtanUp_exact : rup q11EdgeS001G009082P01AtanRatio = q11EdgeS001G009082P01AtanUp := by
  have hBridge1 : q11EdgeS001G009082P01AtanRatio = N3.frac (217459985825000000000) (5076605596642133686823) := rfl
  have hInt2 : 0 < (5076605596642133686823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47098357050 : Int)-1) * 5076605596642133686823 < (217459985825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2988748416019599534672 rfl
  have hInt4 : (217459985825000000000 : Int) * 1099511627776 ≤ (47098357050 : Int) * 5076605596642133686823 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2087857180622534152150 rfl
  have hBridge5 : (rup q11EdgeS001G009082P01AtanRatio) = N3.frac (47098357050) 1099511627776 := root129_rup_cert (47098357050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P01AtanUp = N3.frac (23549178525) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47098357050 : Int) * 549755813888 = (23549178525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082P01AtanRatio) = q11EdgeS001G009082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082P01AtanH0 : Rat := ((8942029264746148039463669129989240663326219888202788443444588758415723675149742319977635577525096577027567069222512818904053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G009082P01AtanH1 : Rat := ((2464352494028326876639500185030852671472699826642410177736503482175668800321988128852321193588292987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G009082P01AtanH2 : Rat := ((1222822520793924919730886112813501389496038868105992256960439289643160131093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G009082P01AtanH3 : Rat := ((144482480732783649591447888672418153723098613600735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G009082P01AtanH4 : Rat := ((13278219718630485129872327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G009082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P01AtanP1 : Rat := ((2218255236715087988401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G009082P01AtanP2 : Rat := ((4920656295213911045453801866427388710536801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G009082P01AtanP3 : Rat := ((10915271594933322128373362839794441673796727878489094299971645201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G009082P01AtanP4 : Rat := ((24212858375628292489810320506804497325976487744981830770614619420835641474121575313601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G009082P01AtanP5 : Rat := ((53710299887578238794527560232098167702955249578608289016364080516468961059436489468137803854352159825542001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G009082P01AtanP6 : Rat := ((119143153991158229868641867858238267986612018465698847027640815601839070409128886487702379621845544462587980614863712594626330401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G009082P01AtanH6_exact : hsum (-q11EdgeS001G009082P01AtanDown ^ 2) 6 0 = q11EdgeS001G009082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge8 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (-2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082P01AtanH5_exact : hsum (-q11EdgeS001G009082P01AtanDown ^ 2) 5 1 = q11EdgeS001G009082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge8 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (-2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2218255236715087988401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH6)) = q11EdgeS001G009082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P01AtanDown ^ 2) 5 0 q11EdgeS001G009082P01AtanH6 q11EdgeS001G009082P01AtanH5 q11EdgeS001G009082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9535b3c4d7921511 : q11EdgeS001G009082P01AtanH4 = N3.frac (13278219718630485129872327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanH4_exact : hsum (-q11EdgeS001G009082P01AtanDown ^ 2) 4 2 = q11EdgeS001G009082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge8 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (-2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P01AtanH4 = N3.frac (13278219718630485129872327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9535b3c4d7921511
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2218255236715087988401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2218255236715087988401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH5) = N3.frac (-2218255236715087988401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2218255236715087988401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278219718630485129872327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH5)) = N3.frac (13278219718630485129872327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278219718630485129872327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278219718630485129872327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH5)) = q11EdgeS001G009082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P01AtanDown ^ 2) 4 1 q11EdgeS001G009082P01AtanH5 q11EdgeS001G009082P01AtanH4 q11EdgeS001G009082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ee2966e830bcc27 : q11EdgeS001G009082P01AtanH3 = N3.frac (144482480732783649591447888672418153723098613600735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanH3_exact : hsum (-q11EdgeS001G009082P01AtanDown ^ 2) 3 3 = q11EdgeS001G009082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge8 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (-2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P01AtanH3 = N3.frac (144482480732783649591447888672418153723098613600735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ee2966e830bcc27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P01AtanH4 = N3.frac (13278219718630485129872327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9535b3c4d7921511
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2218255236715087988401 : Int) * (13278219718630485129872327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-29454480425105615816701395213409317548386879127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH4) = N3.frac (-29454480425105615816701395213409317548386879127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-29454480425105615816701395213409317548386879127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144482480732783649591447888672418153723098613600735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH4)) = N3.frac (144482480732783649591447888672418153723098613600735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144482480732783649591447888672418153723098613600735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144482480732783649591447888672418153723098613600735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH4)) = q11EdgeS001G009082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P01AtanDown ^ 2) 3 2 q11EdgeS001G009082P01AtanH4 q11EdgeS001G009082P01AtanH3 q11EdgeS001G009082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_401441447bb83e8e : q11EdgeS001G009082P01AtanH2 = N3.frac (1222822520793924919730886112813501389496038868105992256960439289643160131093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanH2_exact : hsum (-q11EdgeS001G009082P01AtanDown ^ 2) 2 4 = q11EdgeS001G009082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge8 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (-2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P01AtanH2 = N3.frac (1222822520793924919730886112813501389496038868105992256960439289643160131093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_401441447bb83e8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P01AtanH3 = N3.frac (144482480732783649591447888672418153723098613600735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ee2966e830bcc27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2218255236715087988401 : Int) * (144482480732783649591447888672418153723098613600735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-320499019499084134067811040268228394481494485762336203566761570525074735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH3) = N3.frac (-320499019499084134067811040268228394481494485762336203566761570525074735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-320499019499084134067811040268228394481494485762336203566761570525074735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222822520793924919730886112813501389496038868105992256960439289643160131093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH3)) = N3.frac (1222822520793924919730886112813501389496038868105992256960439289643160131093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222822520793924919730886112813501389496038868105992256960439289643160131093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222822520793924919730886112813501389496038868105992256960439289643160131093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH3)) = q11EdgeS001G009082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P01AtanDown ^ 2) 2 3 q11EdgeS001G009082P01AtanH3 q11EdgeS001G009082P01AtanH2 q11EdgeS001G009082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_87e7a2dbdf2e90be : q11EdgeS001G009082P01AtanH1 = N3.frac (2464352494028326876639500185030852671472699826642410177736503482175668800321988128852321193588292987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanH1_exact : hsum (-q11EdgeS001G009082P01AtanDown ^ 2) 1 5 = q11EdgeS001G009082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge8 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (-2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P01AtanH1 = N3.frac (2464352494028326876639500185030852671472699826642410177736503482175668800321988128852321193588292987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87e7a2dbdf2e90be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P01AtanH2 = N3.frac (1222822520793924919730886112813501389496038868105992256960439289643160131093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_401441447bb83e8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2218255236715087988401 : Int) * (1222822520793924919730886112813501389496038868105992256960439289643160131093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2712532460324268526749885594980020893423896679523771552329574858994982954651706424200016823452293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH2) = N3.frac (-2712532460324268526749885594980020893423896679523771552329574858994982954651706424200016823452293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2712532460324268526749885594980020893423896679523771552329574858994982954651706424200016823452293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464352494028326876639500185030852671472699826642410177736503482175668800321988128852321193588292987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH2)) = N3.frac (2464352494028326876639500185030852671472699826642410177736503482175668800321988128852321193588292987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464352494028326876639500185030852671472699826642410177736503482175668800321988128852321193588292987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464352494028326876639500185030852671472699826642410177736503482175668800321988128852321193588292987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH2)) = q11EdgeS001G009082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P01AtanDown ^ 2) 1 4 q11EdgeS001G009082P01AtanH2 q11EdgeS001G009082P01AtanH1 q11EdgeS001G009082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f989d9bbc80e325e : q11EdgeS001G009082P01AtanH0 = N3.frac (8942029264746148039463669129989240663326219888202788443444588758415723675149742319977635577525096577027567069222512818904053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanH0_exact : hsum (-q11EdgeS001G009082P01AtanDown ^ 2) 0 6 = q11EdgeS001G009082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge8 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (-2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P01AtanH0 = N3.frac (8942029264746148039463669129989240663326219888202788443444588758415723675149742319977635577525096577027567069222512818904053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f989d9bbc80e325e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P01AtanH1 = N3.frac (2464352494028326876639500185030852671472699826642410177736503482175668800321988128852321193588292987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87e7a2dbdf2e90be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2218255236715087988401 : Int) * (2464352494028326876639500185030852671472699826642410177736503482175668800321988128852321193588292987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5466562824990223694090801001195481226210683950471028513645911997620335138612419414085571590581008897837421663057245643787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH1) = N3.frac (-5466562824990223694090801001195481226210683950471028513645911997620335138612419414085571590581008897837421663057245643787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5466562824990223694090801001195481226210683950471028513645911997620335138612419414085571590581008897837421663057245643787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942029264746148039463669129989240663326219888202788443444588758415723675149742319977635577525096577027567069222512818904053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH1)) = N3.frac (8942029264746148039463669129989240663326219888202788443444588758415723675149742319977635577525096577027567069222512818904053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942029264746148039463669129989240663326219888202788443444588758415723675149742319977635577525096577027567069222512818904053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942029264746148039463669129989240663326219888202788443444588758415723675149742319977635577525096577027567069222512818904053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P01AtanDown ^ 2)) * q11EdgeS001G009082P01AtanH1)) = q11EdgeS001G009082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P01AtanDown ^ 2) 0 5 q11EdgeS001G009082P01AtanH1 q11EdgeS001G009082P01AtanH0 q11EdgeS001G009082P01AtanH1_exact hBridge33
theorem q11EdgeS001G009082P01AtanP0_exact : (q11EdgeS001G009082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G009082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5fd0ad2c3d90b7fa : q11EdgeS001G009082P01AtanP1 = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanP1_exact : (q11EdgeS001G009082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G009082P01AtanP1 = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5fd0ad2c3d90b7fa
  have hBridge2 : q11EdgeS001G009082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge10 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2218255236715087988401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P01AtanP0 * (q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2218255236715087988401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2218255236715087988401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P01AtanP0 * (q11EdgeS001G009082P01AtanDown ^ 2)) = q11EdgeS001G009082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01AtanDown ^ 2) 0 q11EdgeS001G009082P01AtanP0 q11EdgeS001G009082P01AtanP1 q11EdgeS001G009082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c56c35bc30dc425d : q11EdgeS001G009082P01AtanP2 = N3.frac (4920656295213911045453801866427388710536801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanP2_exact : (q11EdgeS001G009082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G009082P01AtanP2 = N3.frac (4920656295213911045453801866427388710536801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c56c35bc30dc425d
  have hBridge2 : q11EdgeS001G009082P01AtanP1 = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5fd0ad2c3d90b7fa
  have hBridge3 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge10 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2218255236715087988401 : Int) * (2218255236715087988401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4920656295213911045453801866427388710536801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P01AtanP1 * (q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (4920656295213911045453801866427388710536801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4920656295213911045453801866427388710536801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4920656295213911045453801866427388710536801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P01AtanP1 * (q11EdgeS001G009082P01AtanDown ^ 2)) = q11EdgeS001G009082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01AtanDown ^ 2) 1 q11EdgeS001G009082P01AtanP1 q11EdgeS001G009082P01AtanP2 q11EdgeS001G009082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_be14def221af7f69 : q11EdgeS001G009082P01AtanP3 = N3.frac (10915271594933322128373362839794441673796727878489094299971645201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanP3_exact : (q11EdgeS001G009082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G009082P01AtanP3 = N3.frac (10915271594933322128373362839794441673796727878489094299971645201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be14def221af7f69
  have hBridge2 : q11EdgeS001G009082P01AtanP2 = N3.frac (4920656295213911045453801866427388710536801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c56c35bc30dc425d
  have hBridge3 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge10 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4920656295213911045453801866427388710536801 : Int) * (2218255236715087988401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10915271594933322128373362839794441673796727878489094299971645201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P01AtanP2 * (q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (10915271594933322128373362839794441673796727878489094299971645201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10915271594933322128373362839794441673796727878489094299971645201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10915271594933322128373362839794441673796727878489094299971645201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P01AtanP2 * (q11EdgeS001G009082P01AtanDown ^ 2)) = q11EdgeS001G009082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01AtanDown ^ 2) 2 q11EdgeS001G009082P01AtanP2 q11EdgeS001G009082P01AtanP3 q11EdgeS001G009082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5a5e89bc97deac36 : q11EdgeS001G009082P01AtanP4 = N3.frac (24212858375628292489810320506804497325976487744981830770614619420835641474121575313601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanP4_exact : (q11EdgeS001G009082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G009082P01AtanP4 = N3.frac (24212858375628292489810320506804497325976487744981830770614619420835641474121575313601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5e89bc97deac36
  have hBridge2 : q11EdgeS001G009082P01AtanP3 = N3.frac (10915271594933322128373362839794441673796727878489094299971645201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be14def221af7f69
  have hBridge3 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge10 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10915271594933322128373362839794441673796727878489094299971645201 : Int) * (2218255236715087988401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24212858375628292489810320506804497325976487744981830770614619420835641474121575313601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P01AtanP3 * (q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (24212858375628292489810320506804497325976487744981830770614619420835641474121575313601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24212858375628292489810320506804497325976487744981830770614619420835641474121575313601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24212858375628292489810320506804497325976487744981830770614619420835641474121575313601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P01AtanP3 * (q11EdgeS001G009082P01AtanDown ^ 2)) = q11EdgeS001G009082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01AtanDown ^ 2) 3 q11EdgeS001G009082P01AtanP3 q11EdgeS001G009082P01AtanP4 q11EdgeS001G009082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_de40406b3e59d7a5 : q11EdgeS001G009082P01AtanP5 = N3.frac (53710299887578238794527560232098167702955249578608289016364080516468961059436489468137803854352159825542001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanP5_exact : (q11EdgeS001G009082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G009082P01AtanP5 = N3.frac (53710299887578238794527560232098167702955249578608289016364080516468961059436489468137803854352159825542001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de40406b3e59d7a5
  have hBridge2 : q11EdgeS001G009082P01AtanP4 = N3.frac (24212858375628292489810320506804497325976487744981830770614619420835641474121575313601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5e89bc97deac36
  have hBridge3 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge10 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24212858375628292489810320506804497325976487744981830770614619420835641474121575313601 : Int) * (2218255236715087988401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (53710299887578238794527560232098167702955249578608289016364080516468961059436489468137803854352159825542001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P01AtanP4 * (q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (53710299887578238794527560232098167702955249578608289016364080516468961059436489468137803854352159825542001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53710299887578238794527560232098167702955249578608289016364080516468961059436489468137803854352159825542001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (53710299887578238794527560232098167702955249578608289016364080516468961059436489468137803854352159825542001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P01AtanP4 * (q11EdgeS001G009082P01AtanDown ^ 2)) = q11EdgeS001G009082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01AtanDown ^ 2) 4 q11EdgeS001G009082P01AtanP4 q11EdgeS001G009082P01AtanP5 q11EdgeS001G009082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f7a9284db087a29e : q11EdgeS001G009082P01AtanP6 = N3.frac (119143153991158229868641867858238267986612018465698847027640815601839070409128886487702379621845544462587980614863712594626330401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanP6_exact : (q11EdgeS001G009082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G009082P01AtanP6 = N3.frac (119143153991158229868641867858238267986612018465698847027640815601839070409128886487702379621845544462587980614863712594626330401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f7a9284db087a29e
  have hBridge2 : q11EdgeS001G009082P01AtanP5 = N3.frac (53710299887578238794527560232098167702955249578608289016364080516468961059436489468137803854352159825542001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_de40406b3e59d7a5
  have hBridge3 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47098357049 : Int) * (47098357049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2218255236715087988401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P01AtanDown ^ 2) = (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanDown) := pow_two q11EdgeS001G009082P01AtanDown
  have hBridge10 : (q11EdgeS001G009082P01AtanDown ^ 2) = N3.frac (2218255236715087988401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53710299887578238794527560232098167702955249578608289016364080516468961059436489468137803854352159825542001 : Int) * (2218255236715087988401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (119143153991158229868641867858238267986612018465698847027640815601839070409128886487702379621845544462587980614863712594626330401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P01AtanP5 * (q11EdgeS001G009082P01AtanDown ^ 2)) = N3.frac (119143153991158229868641867858238267986612018465698847027640815601839070409128886487702379621845544462587980614863712594626330401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119143153991158229868641867858238267986612018465698847027640815601839070409128886487702379621845544462587980614863712594626330401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (119143153991158229868641867858238267986612018465698847027640815601839070409128886487702379621845544462587980614863712594626330401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P01AtanP5 * (q11EdgeS001G009082P01AtanDown ^ 2)) = q11EdgeS001G009082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P01AtanDown ^ 2) 5 q11EdgeS001G009082P01AtanP5 q11EdgeS001G009082P01AtanP6 q11EdgeS001G009082P01AtanP5_exact hBridge19
def q11EdgeS001G009082P01AtanSeries : QI := ⟨((6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151 : Rat) / (45045 * 2 ^ 520)), ((6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G009082P01AtanShifted : QI := ⟨((6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151 : Rat) / (45045 * 2 ^ 520)), ((6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G009082P01AtanPositive : QI := ⟨((4506029378915276549709554679609908682908164415279611491173639967999116176293500528625899072800415956541763188817843284450776552494747916370845503803139784925105045927630374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4506029378917958648157533124022857120611156704505862105891796331431524553368827319593567678473801370059625555099274105210476281076517068430787800000428745645297640317754374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G009082P01AtanValue : QI := ⟨((1680039244345 : Rat) / 1099511627776), ((1680039244347 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e2a553021901ec10 : q11EdgeS001G009082P01AtanSeries.lo = N3.frac (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9364eb4edf0cf64 : q11EdgeS001G009082P01AtanSeries.hi = N3.frac (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanSeries_exact : atser q11EdgeS001G009082P01AtanRatio = q11EdgeS001G009082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082P01AtanRatio q11EdgeS001G009082P01AtanDown q11EdgeS001G009082P01AtanUp q11EdgeS001G009082P01AtanH0 q11EdgeS001G009082P01AtanP6 q11EdgeS001G009082P01AtanSeries
    q11EdgeS001G009082P01AtanDown_exact q11EdgeS001G009082P01AtanUp_exact q11EdgeS001G009082P01AtanH0_exact q11EdgeS001G009082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P01AtanDown = N3.frac (47098357049) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G009082P01AtanUp = N3.frac (23549178525) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G009082P01AtanH0 = N3.frac (8942029264746148039463669129989240663326219888202788443444588758415723675149742319977635577525096577027567069222512818904053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f989d9bbc80e325e
  have hBridge7 : q11EdgeS001G009082P01AtanP6 = N3.frac (119143153991158229868641867858238267986612018465698847027640815601839070409128886487702379621845544462587980614863712594626330401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f7a9284db087a29e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47098357049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47098357049 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47098357049 : Int) * (8942029264746148039463669129989240663326219888202788443444588758415723675149742319977635577525096577027567069222512818904053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (421154887053621028710071231147832450289727904258059793026764184790835357227925052326652286125082318343052084942036407573722565067219597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanH0) = N3.frac (421154887053621028710071231147832450289727904258059793026764184790835357227925052326652286125082318343052084942036407573722565067219597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47098357049 : Int) * (119143153991158229868641867858238267986612018465698847027640815601839070409128886487702379621845544462587980614863712594626330401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5611446806619559699408111061097582861748799197532065456615459505340986359167402804857598223076623053428773533574741692255429107962941346649 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanP6) = N3.frac (5611446806619559699408111061097582861748799197532065456615459505340986359167402804857598223076623053428773533574741692255429107962941346649) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5611446806619559699408111061097582861748799197532065456615459505340986359167402804857598223076623053428773533574741692255429107962941346649 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5611446806619559699408111061097582861748799197532065456615459505340986359167402804857598223076623053428773533574741692255429107962941346649 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanP6) / (13 : Rat)) = N3.frac (5611446806619559699408111061097582861748799197532065456615459505340986359167402804857598223076623053428773533574741692255429107962941346649) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((421154887053621028710071231147832450289727904258059793026764184790835357227925052326652286125082318343052084942036407573722565067219597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5611446806619559699408111061097582861748799197532065456615459505340986359167402804857598223076623053428773533574741692255429107962941346649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanH0) - ((q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanP6) / (13 : Rat))) = N3.frac (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((421154887053621028710071231147832450289727904258059793026764184790835357227925052326652286125082318343052084942036407573722565067219597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5611446806619559699408111061097582861748799197532065456615459505340986359167402804857598223076623053428773533574741692255429107962941346649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6618885221208069955572071262931316122060765750960697671856513630008149141760771815660542251756803503975647525241411667317767621534075404847734157456804439842721 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanH0) + ((q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanP6) / (13 : Rat))) = N3.frac (6618885221208069955572071262931316122060765750960697671856513630008149141760771815660542251756803503975647525241411667317767621534075404847734157456804439842721) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23549178525 : Int) * 1099511627776 - (47098357049 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G009082P01AtanUp - q11EdgeS001G009082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6618885221208069955572071262931316122060765750960697671856513630008149141760771815660542251756803503975647525241411667317767621534075404847734157456804439842721 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanH0) + ((q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P01AtanUp - q11EdgeS001G009082P01AtanDown)) = N3.frac (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082P01AtanSeries.lo = N3.frac (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2a553021901ec10
  have hBridge52 : q11EdgeS001G009082P01AtanSeries.hi = N3.frac (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9364eb4edf0cf64
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanH0) - ((q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanP6) / (13 : Rat))) = q11EdgeS001G009082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanH0) + ((q11EdgeS001G009082P01AtanDown * q11EdgeS001G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P01AtanUp - q11EdgeS001G009082P01AtanDown)) = q11EdgeS001G009082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e17a0775b0ec7086 : q11EdgeS001G009082P01AtanShifted.lo = N3.frac (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5ea2f9f860f6ec3 : q11EdgeS001G009082P01AtanShifted.hi = N3.frac (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanShifted_exact : atanS q11EdgeS001G009082P01AtanReduced = q11EdgeS001G009082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082P01AtanReduced q11EdgeS001G009082P01AtanRatio q11EdgeS001G009082P01AtanIndex q11EdgeS001G009082P01AtanSeries q11EdgeS001G009082P01AtanShifted
    q11EdgeS001G009082P01AtanIndex_exact q11EdgeS001G009082P01AtanRatio_exact q11EdgeS001G009082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P01AtanSeries.lo = N3.frac (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2a553021901ec10
  have hBridge5 : q11EdgeS001G009082P01AtanSeries.hi = N3.frac (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9364eb4edf0cf64
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082P01AtanSeries.lo) = N3.frac (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082P01AtanSeries.hi) = N3.frac (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082P01AtanShifted.lo = N3.frac (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e17a0775b0ec7086
  have hBridge17 : q11EdgeS001G009082P01AtanShifted.hi = N3.frac (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5ea2f9f860f6ec3
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082P01AtanSeries.lo) = q11EdgeS001G009082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082P01AtanSeries.hi) = q11EdgeS001G009082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_767afce10082867e : q11EdgeS001G009082P01AtanPositive.lo = N3.frac (4506029378915276549709554679609908682908164415279611491173639967999116176293500528625899072800415956541763188817843284450776552494747916370845503803139784925105045927630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bddd7da460aa1d5 : q11EdgeS001G009082P01AtanPositive.hi = N3.frac (4506029378917958648157533124022857120611156704505862105891796331431524553368827319593567678473801370059625555099274105210476281076517068430787800000428745645297640317754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P01AtanPositive_exact : atanP q11EdgeS001G009082P01AtanMagnitude = q11EdgeS001G009082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082P01AtanMagnitude q11EdgeS001G009082P01AtanReduced q11EdgeS001G009082P01AtanShifted q11EdgeS001G009082P01AtanPositive
    q11EdgeS001G009082P01AtanReduced_exact q11EdgeS001G009082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P01AtanMagnitude = N3.frac (5076605596642133686823) (217459985825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (217459985825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217459985824999999999 rfl
  have hInt7 : (1 : Int) * 217459985825000000000 < (5076605596642133686823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4859145610817133686822 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082P01AtanShifted.lo = N3.frac (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e17a0775b0ec7086
  have hBridge24 : q11EdgeS001G009082P01AtanShifted.hi = N3.frac (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5ea2f9f860f6ec3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6618885221348689119021055132993900169276798927203143275192857255498599867007096685635678594115122692388142521082306071430131382862400858912207698268426280820641 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4506029378915276549709554679609908682908164415279611491173639967999116176293500528625899072800415956541763188817843284450776552494747916370845503803139784925105045927630374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P01AtanShifted.hi) = N3.frac (4506029378915276549709554679609908682908164415279611491173639967999116176293500528625899072800415956541763188817843284450776552494747916370845503803139784925105045927630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6618885221208069916684744893057767405162556097554448439937335191110935527415637443647506782726702066312491839320413907056367033861115477517610439273620907565151 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4506029378917958648157533124022857120611156704505862105891796331431524553368827319593567678473801370059625555099274105210476281076517068430787800000428745645297640317754374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P01AtanShifted.lo) = N3.frac (4506029378917958648157533124022857120611156704505862105891796331431524553368827319593567678473801370059625555099274105210476281076517068430787800000428745645297640317754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082P01AtanPositive.lo = N3.frac (4506029378915276549709554679609908682908164415279611491173639967999116176293500528625899072800415956541763188817843284450776552494747916370845503803139784925105045927630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_767afce10082867e
  have hBridge46 : q11EdgeS001G009082P01AtanPositive.hi = N3.frac (4506029378917958648157533124022857120611156704505862105891796331431524553368827319593567678473801370059625555099274105210476281076517068430787800000428745645297640317754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bddd7da460aa1d5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4506029378915276549709554679609908682908164415279611491173639967999116176293500528625899072800415956541763188817843284450776552494747916370845503803139784925105045927630374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4506029378915276549709554679609908682908164415279611491173639967999116176293500528625899072800415956541763188817843284450776552494747916370845503803139784925105045927630374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P01AtanShifted.hi) = q11EdgeS001G009082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4506029378917958648157533124022857120611156704505862105891796331431524553368827319593567678473801370059625555099274105210476281076517068430787800000428745645297640317754374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4506029378917958648157533124022857120611156704505862105891796331431524553368827319593567678473801370059625555099274105210476281076517068430787800000428745645297640317754374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P01AtanShifted.lo) = q11EdgeS001G009082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082P01AtanValue_exact : atanI q11EdgeS001G009082P01AtanArgument = q11EdgeS001G009082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082P01AtanArgument q11EdgeS001G009082P01AtanMagnitude q11EdgeS001G009082P01AtanPositive q11EdgeS001G009082P01AtanValue
    q11EdgeS001G009082P01AtanMagnitude_exact q11EdgeS001G009082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P01AtanArgument = N3.frac (5076605596642133686823) (217459985825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (217459985825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217459985824999999999 rfl
  have hInt7 : (0 : Int) * 217459985825000000000 ≤ (5076605596642133686823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076605596642133686823 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P01AtanPositive.lo = N3.frac (4506029378915276549709554679609908682908164415279611491173639967999116176293500528625899072800415956541763188817843284450776552494747916370845503803139784925105045927630374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_767afce10082867e
  have hBridge10 : q11EdgeS001G009082P01AtanPositive.hi = N3.frac (4506029378917958648157533124022857120611156704505862105891796331431524553368827319593567678473801370059625555099274105210476281076517068430787800000428745645297640317754374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bddd7da460aa1d5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1680039244345 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4506029378915276549709554679609908682908164415279611491173639967999116176293500528625899072800415956541763188817843284450776552494747916370845503803139784925105045927630374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 342803640482368710630220164435595532243346479330491324206177682681830282703725567864736500031502995019906427357378374103269741326165120942499976056876447680112748749737951232 rfl
  have hInt13 : (4506029378915276549709554679609908682908164415279611491173639967999116176293500528625899072800415956541763188817843284450776552494747916370845503803139784925105045927630374307 : Int) * 1099511627776 < ((1680039244345 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2606193958171265500064662433436388543988626339949705744639319510835976654477245738629601526144904060157327386373140493868934085096023029659243694448392390719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G009082P01AtanPositive.lo) = N3.frac (1680039244345) 1099511627776 := root129_rdn_cert (1680039244345 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1680039244347 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4506029378917958648157533124022857120611156704505862105891796331431524553368827319593567678473801370059625555099274105210476281076517068430787800000428745645297640317754374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 342804472220997172976607036936793809142774598131020874620657719234985449526557073046663091494820741869810469460001020057458214194394586853076345245892339385878453218101428223 rfl
  have hInt17 : (4506029378917958648157533124022857120611156704505862105891796331431524553368827319593567678473801370059625555099274105210476281076517068430787800000428745645297640317754374749 : Int) * 1099511627776 ≤ (1680039244347 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2606193126432637037718275560935190267089198221149176194224839474282821487654414233447674934681586313307423344270517847914745612227793563748667325259376499014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G009082P01AtanPositive.hi) = N3.frac (1680039244347) 1099511627776 := root129_rup_cert (1680039244347 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082P01AtanValue.lo = N3.frac (1680039244345) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G009082P01AtanValue.hi = N3.frac (1680039244347) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680039244345 : Int) * 1099511627776 = (1680039244345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082P01AtanPositive.lo) = q11EdgeS001G009082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680039244347 : Int) * 1099511627776 = (1680039244347 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082P01AtanPositive.hi) = q11EdgeS001G009082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082P01 : EV := ⟨⟨((-505473234545 : Rat) / 1099511627776), ((-252736617271 : Rat) / 549755813888)⟩, ⟨((778263972383 : Rat) / 1099511627776), ((24320749137 : Rat) / 34359738368)⟩, ⟨((1680039244345 : Rat) / 1099511627776), ((1680039244347 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G009082P01AtU_exact : edge q11EdgeS001G009082P01U q11EdgeS001G009082Y = q11EdgeS001G009082P01 := by
  refine q11Edge082_exact q11EdgeS001G009082P01U q11EdgeS001G009082Y q11EdgeS001G009082P01LogArgument q11EdgeS001G009082P01AtanArgument q11EdgeS001G009082P01LogValue q11EdgeS001G009082P01AtanValue q11EdgeS001G009082P01
    q11EdgeS001G009082P01LogArgument_exact q11EdgeS001G009082P01AtanArgument_exact q11EdgeS001G009082P01LogValue_exact q11EdgeS001G009082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P01U = N3.frac (5076605596642133686823) (2503607013248031822500) := rfl
  have hBridge5 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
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
  have hInt17 : 0 < (2503607013248031822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503607013248031822499 rfl
  have hInt18 : (0 : Int) * 2503607013248031822500 ≤ (5076605596642133686823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5076605596642133686823 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082P01LogValue.lo = N3.frac (778263972383) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G009082P01LogValue.hi = N3.frac (24320749137) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (778263972383 : Int) * (1099511627776 : Int) = (778263972383 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.lo) = N3.frac (778263972383) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (24320749137 : Int) * (34359738368 : Int) = (24320749137 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.hi) = N3.frac (24320749137) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082P01AtanValue.lo = N3.frac (1680039244345) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G009082P01AtanValue.hi = N3.frac (1680039244347) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((778263972383 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321247655393 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.lo) - (1 : Rat)) = N3.frac (-321247655393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5076605596642133686823 : Int) * (-321247655393 : Int) * (2752745022447753065985222901760000 : Int) = (-1630847645276267320568751688986439 : Int) * 2503607013248031822500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1630847645276267320568751688986439) (2752745022447753065985222901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (1680039244345 : Int) * (8602328195149228331203821568 : Int) = (1141691594564710660655078125 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082P01AtanValue.lo) = N3.frac (1141691594564710660655078125) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1630847645276267320568751688986439 : Int) * 8602328195149228331203821568 + (1141691594564710660655078125 : Int) * 2752745022447753065985222901760000) * (2752745022447753065985222901760000 : Int) = (-1265506335015559909159126688986439 : Int) * 2752745022447753065985222901760000 * 8602328195149228331203821568 := rfl
  have hBridge57 : ((q11EdgeS001G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P01AtanValue.lo)) = N3.frac (-1265506335015559909159126688986439) (2752745022447753065985222901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((24320749137 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-10038989231 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.hi) - (1 : Rat)) = N3.frac (-10038989231) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86023281951492283312038215680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5076605596642133686823 : Int) * (-10038989231 : Int) * (86023281951492283312038215680000 : Int) = (-50963988914724709842878423603113 : Int) * 2503607013248031822500 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS001G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.hi) - (1 : Rat))) = N3.frac (-50963988914724709842878423603113) (86023281951492283312038215680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (1680039244347 : Int) * (8602328195149228331203821568 : Int) = (1141691594566069785566484375 : Int) * 1001442805299212729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082P01AtanValue.hi) = N3.frac (1141691594566069785566484375) (8602328195149228331203821568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86023281951492283312038215680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8602328195149228331203821568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86023281951492283312038215680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-50963988914724709842878423603113 : Int) * 8602328195149228331203821568 + (1141691594566069785566484375 : Int) * 86023281951492283312038215680000) * (86023281951492283312038215680000 : Int) = (-39547072969064011987213579853113 : Int) * 86023281951492283312038215680000 * 8602328195149228331203821568 := rfl
  have hBridge77 : ((q11EdgeS001G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P01AtanValue.hi)) = N3.frac (-39547072969064011987213579853113) (86023281951492283312038215680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752745022447753065985222901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-505473234545 : Int) * 2752745022447753065985222901760000 ≤ (-1265506335015559909159126688986439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516113523393360111353136819470336 rfl
  have hInt80 : (-1265506335015559909159126688986439 : Int) * 1099511627776 < ((-505473234545 : Int)+1) * 2752745022447753065985222901760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2236631499054392954632086082289663 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P01AtanValue.lo))) = N3.frac (-505473234545) 1099511627776 := root129_rdn_cert (-505473234545 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86023281951492283312038215680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-505473234542 : Int)-1) * 86023281951492283312038215680000 < (-39547072969064011987213579853113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33456560238118166927426623373311 rfl
  have hInt84 : (-39547072969064011987213579853113 : Int) * 1099511627776 ≤ (-505473234542 : Int) * 86023281951492283312038215680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52566721713374116384611592306688 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P01AtanValue.hi))) = N3.frac (-505473234542) 1099511627776 := root129_rup_cert (-505473234542 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082P01.g.lo = N3.frac (-505473234545) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-505473234545 : Int) * 1099511627776 = (-505473234545 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P01AtanValue.lo))) = q11EdgeS001G009082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082P01.g.hi = N3.frac (-252736617271) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-505473234542 : Int) * 549755813888 = (-252736617271 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P01AtanValue.hi))) = q11EdgeS001G009082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082P01.l.lo = N3.frac (778263972383) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778263972383 : Int) * 1099511627776 = (778263972383 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.lo) = q11EdgeS001G009082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082P01.l.hi = N3.frac (24320749137) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (24320749137 : Int) * 34359738368 = (24320749137 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P01LogValue.hi) = q11EdgeS001G009082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082P01.a.lo = N3.frac (1680039244345) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1680039244345 : Int) * 1099511627776 = (1680039244345 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G009082P01AtanValue.lo = q11EdgeS001G009082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082P01.a.hi = N3.frac (1680039244347) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1680039244347 : Int) * 1099511627776 = (1680039244347 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G009082P01AtanValue.hi = q11EdgeS001G009082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082P01_exact : edge (q11EdgeS001G009082X - pinnedEdge 1) q11EdgeS001G009082Y = q11EdgeS001G009082P01 := by
  rw [q11EdgeS001G009082P01U_exact]
  exact q11EdgeS001G009082P01AtU_exact

end Li2Lean.P0.Q11Data
end
