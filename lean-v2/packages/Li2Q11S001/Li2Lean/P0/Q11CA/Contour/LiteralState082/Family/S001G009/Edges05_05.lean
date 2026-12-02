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
def q11EdgeS001G009082P05U : Rat := ((3824802090018117775573 : Rat) / 2503607013248031822500)
def q11EdgeS001G009082P05LogArgument : Rat := ((14676399873241971112686475948931713595478329 : Rat) / 6268048076784730589577862169972671506250000)
def q11EdgeS001G009082P05AtanArgument : Rat := ((3824802090018117775573 : Rat) / 217459985825000000000)
theorem q11EdgeS001G009082P05U_exact : q11EdgeS001G009082X - pinnedEdge 5 = q11EdgeS001G009082P05U := by
  have hBridge1 : q11EdgeS001G009082X = N3.frac (12030916453220291240521) (5007214026496063645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007214026496063645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030916453220291240521 : Int) * 32 - (28 : Int) * 5007214026496063645000) * (2503607013248031822500 : Int) = (3824802090018117775573 : Int) * 5007214026496063645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G009082X - pinnedEdge 5) = N3.frac (3824802090018117775573) (2503607013248031822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G009082P05U = N3.frac (3824802090018117775573) (2503607013248031822500) := rfl
  have hInt9 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3824802090018117775573 : Int) * 2503607013248031822500 = (3824802090018117775573 : Int) * 2503607013248031822500 := rfl
  have hBridge12 : (q11EdgeS001G009082X - pinnedEdge 5) = q11EdgeS001G009082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G009082P05LogArgument_exact : q11EdgeS001G009082P05U ^ 2 + q11EdgeS001G009082Y ^ 2 = q11EdgeS001G009082P05LogArgument := by
  have hBridge1 : q11EdgeS001G009082P05U = N3.frac (3824802090018117775573) (2503607013248031822500) := rfl
  have hInt2 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3824802090018117775573 : Int) * (3824802090018117775573 : Int) * (6268048076784730589577862169972671506250000 : Int) = (14629111027806961911755850948931713595478329 : Int) * 2503607013248031822500 * 2503607013248031822500 := rfl
  have hBridge6 : (q11EdgeS001G009082P05U * q11EdgeS001G009082P05U) = N3.frac (14629111027806961911755850948931713595478329) (6268048076784730589577862169972671506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05U ^ 2) = (q11EdgeS001G009082P05U * q11EdgeS001G009082P05U) := pow_two q11EdgeS001G009082P05U
  have hBridge8 : (q11EdgeS001G009082P05U ^ 2) = N3.frac (14629111027806961911755850948931713595478329) (6268048076784730589577862169972671506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14629111027806961911755850948931713595478329 : Int) * 1002887692285556894332457947195627441 + (7566215269601472148900000000000000 : Int) * 6268048076784730589577862169972671506250000) * (6268048076784730589577862169972671506250000 : Int) = (14676399873241971112686475948931713595478329 : Int) * 6268048076784730589577862169972671506250000 * 1002887692285556894332457947195627441 := rfl
  have hBridge21 : ((q11EdgeS001G009082P05U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = N3.frac (14676399873241971112686475948931713595478329) (6268048076784730589577862169972671506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G009082P05LogArgument = N3.frac (14676399873241971112686475948931713595478329) (6268048076784730589577862169972671506250000) := rfl
  have hInt23 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14676399873241971112686475948931713595478329 : Int) * 6268048076784730589577862169972671506250000 = (14676399873241971112686475948931713595478329 : Int) * 6268048076784730589577862169972671506250000 := rfl
  have hBridge26 : ((q11EdgeS001G009082P05U ^ 2) + (q11EdgeS001G009082Y ^ 2)) = q11EdgeS001G009082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G009082P05AtanArgument_exact : q11EdgeS001G009082P05U / q11EdgeS001G009082Y = q11EdgeS001G009082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G009082P05U = N3.frac (3824802090018117775573) (2503607013248031822500) := rfl
  have hBridge2 : q11EdgeS001G009082Y = N3.frac (86983994330000000) (1001442805299212729) := rfl
  have hInt3 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86983994330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3824802090018117775573 : Int) * 1001442805299212729 * (217459985825000000000 : Int) = (3824802090018117775573 : Int) * 2503607013248031822500 * (86983994330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G009082P05U / q11EdgeS001G009082Y) = N3.frac (3824802090018117775573) (217459985825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G009082P05AtanArgument = N3.frac (3824802090018117775573) (217459985825000000000) := rfl
  have hInt10 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3824802090018117775573 : Int) * 217459985825000000000 = (3824802090018117775573 : Int) * 217459985825000000000 := rfl
  have hBridge13 : (q11EdgeS001G009082P05U / q11EdgeS001G009082Y) = q11EdgeS001G009082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G009082P05LogK : Int := 1
def q11EdgeS001G009082P05LogDown : Rat := ((643616326679 : Rat) / 549755813888)
def q11EdgeS001G009082P05LogUp : Rat := ((1287232653359 : Rat) / 1099511627776)
def q11EdgeS001G009082P05LogY : Rat := ((93860512791 : Rat) / 1193372140567)
theorem q11EdgeS001G009082P05LogK_exact : logRed q11EdgeS001G009082P05LogArgument = q11EdgeS001G009082P05LogK := by
  have hBridge1 : q11EdgeS001G009082P05LogArgument = N3.frac (14676399873241971112686475948931713595478329) (6268048076784730589577862169972671506250000) := rfl
  have hInt2 : (6268048076784730589577862169972671506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-996239547911388701493936437440611347614231 : Int) * 14676399873241971112686475948931713595478329 + (2332657598597339790592101310786241737309506 : Int) * 6268048076784730589577862169972671506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G009082P05LogArgument.num = (14676399873241971112686475948931713595478329 : Int) ∧ q11EdgeS001G009082P05LogArgument.den = (6268048076784730589577862169972671506250000 : Nat) := N3.canonical hInt2 (-996239547911388701493936437440611347614231) (2332657598597339790592101310786241737309506) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14676399873241971112686475948931713595478329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14676399873241971112686475948931713595478329 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14676399873241971112686475948931713595478329 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6268048076784730589577862169972671506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6268048076784730589577862169972671506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6268048076784730589577862169972671506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12536096153569461179155724339945343012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14676399873241971112686475948931713595478329 : Int) * 1 * (12536096153569461179155724339945343012500000 : Int) = (14676399873241971112686475948931713595478329 : Int) * 6268048076784730589577862169972671506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G009082P05LogArgument / pow2z (1 : Int)) = N3.frac (14676399873241971112686475948931713595478329) (12536096153569461179155724339945343012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12536096153569461179155724339945343012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12536096153569461179155724339945343012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14676399873241971112686475948931713595478329 : Int) * 3 ≤ (4 : Int) * 12536096153569461179155724339945343012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6115184994551931378563469512986231263565013 rfl
  have hBridge42 : (q11EdgeS001G009082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12536096153569461179155724339945343012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12536096153569461179155724339945343012499999 rfl
  have hInt45 : (2 : Int) * 12536096153569461179155724339945343012500000 ≤ (14676399873241971112686475948931713595478329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18957007312586990979747979166904454761434987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G009082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G009082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G009082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14676399873241971112686475948931713595478329 : Int) - (Nat.log2 6268048076784730589577862169972671506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G009082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G009082P05LogDown_exact : rdn (q11EdgeS001G009082P05LogArgument / pow2z q11EdgeS001G009082P05LogK) = q11EdgeS001G009082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P05LogArgument = N3.frac (14676399873241971112686475948931713595478329) (6268048076784730589577862169972671506250000) := rfl
  have hInt10 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12536096153569461179155724339945343012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14676399873241971112686475948931713595478329 : Int) * 1 * (12536096153569461179155724339945343012500000 : Int) = (14676399873241971112686475948931713595478329 : Int) * 6268048076784730589577862169972671506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P05LogArgument / pow2z q11EdgeS001G009082P05LogK) = N3.frac (14676399873241971112686475948931713595478329) (12536096153569461179155724339945343012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12536096153569461179155724339945343012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287232653358 : Int) * 12536096153569461179155724339945343012500000 ≤ (14676399873241971112686475948931713595478329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9524368029678650568715588957587151147466304 rfl
  have hInt18 : (14676399873241971112686475948931713595478329 : Int) * 1099511627776 < ((1287232653358 : Int)+1) * 12536096153569461179155724339945343012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3011728123890810610440135382358191865033695 rfl
  have hBridge19 : (rdn (q11EdgeS001G009082P05LogArgument / pow2z q11EdgeS001G009082P05LogK)) = N3.frac (1287232653358) 1099511627776 := root129_rdn_cert (1287232653358 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P05LogDown = N3.frac (643616326679) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287232653358 : Int) * 549755813888 = (643616326679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G009082P05LogArgument / pow2z q11EdgeS001G009082P05LogK)) = q11EdgeS001G009082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P05LogUp_exact : rup (q11EdgeS001G009082P05LogArgument / pow2z q11EdgeS001G009082P05LogK) = q11EdgeS001G009082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G009082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G009082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P05LogArgument = N3.frac (14676399873241971112686475948931713595478329) (6268048076784730589577862169972671506250000) := rfl
  have hInt10 : (6268048076784730589577862169972671506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12536096153569461179155724339945343012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14676399873241971112686475948931713595478329 : Int) * 1 * (12536096153569461179155724339945343012500000 : Int) = (14676399873241971112686475948931713595478329 : Int) * 6268048076784730589577862169972671506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P05LogArgument / pow2z q11EdgeS001G009082P05LogK) = N3.frac (14676399873241971112686475948931713595478329) (12536096153569461179155724339945343012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12536096153569461179155724339945343012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287232653359 : Int)-1) * 12536096153569461179155724339945343012500000 < (14676399873241971112686475948931713595478329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9524368029678650568715588957587151147466303 rfl
  have hInt18 : (14676399873241971112686475948931713595478329 : Int) * 1099511627776 ≤ (1287232653359 : Int) * 12536096153569461179155724339945343012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3011728123890810610440135382358191865033696 rfl
  have hBridge19 : (rup (q11EdgeS001G009082P05LogArgument / pow2z q11EdgeS001G009082P05LogK)) = N3.frac (1287232653359) 1099511627776 := root129_rup_cert (1287232653359 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G009082P05LogUp = N3.frac (1287232653359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287232653359 : Int) * 1099511627776 = (1287232653359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G009082P05LogArgument / pow2z q11EdgeS001G009082P05LogK)) = q11EdgeS001G009082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G009082P05LogY_exact : logCoordinate q11EdgeS001G009082P05LogDown = q11EdgeS001G009082P05LogY := by
  have hBridge1 : q11EdgeS001G009082P05LogDown = N3.frac (643616326679) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((643616326679 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (93860512791 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G009082P05LogDown - (1 : Rat)) = N3.frac (93860512791) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((643616326679 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1193372140567 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G009082P05LogDown + (1 : Rat)) = N3.frac (1193372140567) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93860512791 : Int) * 549755813888 * (1193372140567 : Int) = (93860512791 : Int) * 549755813888 * (1193372140567 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G009082P05LogDown - (1 : Rat)) / (q11EdgeS001G009082P05LogDown + (1 : Rat))) = N3.frac (93860512791) (1193372140567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G009082P05LogDown = ((q11EdgeS001G009082P05LogDown - (1 : Rat)) / (q11EdgeS001G009082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G009082P05LogDown = N3.frac (93860512791) (1193372140567) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt23 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93860512791 : Int) * 1193372140567 = (93860512791 : Int) * 1193372140567 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G009082P05LogDown = q11EdgeS001G009082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G009082P05LogH0 : Rat := ((2260047737735441114377894591907352111087931480777848349685699795908804071091045448473923477362272241178939196323855076455628 : Rat) / 2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865)
def q11EdgeS001G009082P05LogH1 : Rat := ((1589585814111833114212277610160545057444176218877736072731294006246297290808891449342950779839366369 : Rat) / 4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355)
def q11EdgeS001G009082P05LogH2 : Rat := ((223393270359297289598197755680805637303817093338102241656100308286069806688 : Rat) / 1112028964575540529284504291635569995534526299179353840777157635062263270065)
def q11EdgeS001G009082P05LogH3 : Rat := ((22417714546984736044640627902952996590206612115735 : Rat) / 156168811446144744506002436861528331105618057198317)
def q11EdgeS001G009082P05LogH4 : Rat := ((15744795887448604949383508 : Rat) / 140989569522264897101067411)
def q11EdgeS001G009082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P05LogP1 : Rat := ((8809795861389474609681 : Rat) / 1424137065881463607081489)
def q11EdgeS001G009082P05LogP2 : Rat := ((77612503119355114929816219132268167298921761 : Rat) / 2028166382417464214363668011188679624748286457121)
def q11EdgeS001G009082P05LogP3 : Rat := ((683750308772972379856650461145846179467699788791599981917632168241 : Rat) / 2888386920975429946193517640611870118271496880985334651369240610551333169)
def q11EdgeS001G009082P05LogP4 : Rat := ((6023700640451907445357055653613279594304031879249459163852125260298873897118393199341121 : Rat) / 4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641)
def q11EdgeS001G009082P05LogP5 : Rat := ((53067572972502341837436868936081297350905845632733821975208237965306221991951784671009981254859448927847992401 : Rat) / 5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449)
def q11EdgeS001G009082P05LogP6 : Rat := ((467514484747135070202441797334882647843879600479391504471490623230619385042477414336183139206861330746587641547177603032678929034081 : Rat) / 8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561)
theorem q11EdgeS001G009082P05LogH6_exact : hsum (q11EdgeS001G009082P05LogY ^ 2) 6 0 = q11EdgeS001G009082P05LogH6 := by
  have hBridge1 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt2 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge6 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge8 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G009082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G009082P05LogH5_exact : hsum (q11EdgeS001G009082P05LogY ^ 2) 5 1 = q11EdgeS001G009082P05LogH5 := by
  have hBridge1 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt2 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge6 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge8 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8809795861389474609681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1424137065881463607081489 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH6)) = q11EdgeS001G009082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 5 0 q11EdgeS001G009082P05LogH6 q11EdgeS001G009082P05LogH5 q11EdgeS001G009082P05LogH6_exact hBridge32
theorem q11EdgeS001G009082P05LogH4_exact : hsum (q11EdgeS001G009082P05LogY ^ 2) 4 2 = q11EdgeS001G009082P05LogH4 := by
  have hBridge1 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt2 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge6 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge8 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P05LogH4 = N3.frac (15744795887448604949383508) (140989569522264897101067411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15665507724696099677896379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8809795861389474609681 : Int) * (1 : Int) * (15665507724696099677896379 : Int) = (8809795861389474609681 : Int) * 1424137065881463607081489 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH5) = N3.frac (8809795861389474609681) (15665507724696099677896379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15665507724696099677896379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140989569522264897101067411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15665507724696099677896379 + (8809795861389474609681 : Int) * 9) * (140989569522264897101067411 : Int) = (15744795887448604949383508 : Int) * 9 * 15665507724696099677896379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH5)) = N3.frac (15744795887448604949383508) (140989569522264897101067411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140989569522264897101067411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140989569522264897101067411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15744795887448604949383508 : Int) * 140989569522264897101067411 = (15744795887448604949383508 : Int) * 140989569522264897101067411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH5)) = q11EdgeS001G009082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 4 1 q11EdgeS001G009082P05LogH5 q11EdgeS001G009082P05LogH4 q11EdgeS001G009082P05LogH5_exact hBridge32
theorem q11EdgeS001G009082P05LogH3_exact : hsum (q11EdgeS001G009082P05LogY ^ 2) 3 3 = q11EdgeS001G009082P05LogH3 := by
  have hBridge1 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt2 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge6 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge8 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P05LogH3 = N3.frac (22417714546984736044640627902952996590206612115735) (156168811446144744506002436861528331105618057198317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P05LogH4 = N3.frac (15744795887448604949383508) (140989569522264897101067411) := rfl
  have hInt19 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140989569522264897101067411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22309830206592106358000348123075475872231151028331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8809795861389474609681 : Int) * (15744795887448604949383508 : Int) * (22309830206592106358000348123075475872231151028331 : Int) = (15412048627518526662897111411074388282208726772 : Int) * 1424137065881463607081489 * 140989569522264897101067411 := rfl
  have hBridge23 : ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH4) = N3.frac (15412048627518526662897111411074388282208726772) (22309830206592106358000348123075475872231151028331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22309830206592106358000348123075475872231151028331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156168811446144744506002436861528331105618057198317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22309830206592106358000348123075475872231151028331 + (15412048627518526662897111411074388282208726772 : Int) * 7) * (156168811446144744506002436861528331105618057198317 : Int) = (22417714546984736044640627902952996590206612115735 : Int) * 7 * 22309830206592106358000348123075475872231151028331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH4)) = N3.frac (22417714546984736044640627902952996590206612115735) (156168811446144744506002436861528331105618057198317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156168811446144744506002436861528331105618057198317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156168811446144744506002436861528331105618057198317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22417714546984736044640627902952996590206612115735 : Int) * 156168811446144744506002436861528331105618057198317 = (22417714546984736044640627902952996590206612115735 : Int) * 156168811446144744506002436861528331105618057198317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH4)) = q11EdgeS001G009082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 3 2 q11EdgeS001G009082P05LogH4 q11EdgeS001G009082P05LogH3 q11EdgeS001G009082P05LogH4_exact hBridge32
theorem q11EdgeS001G009082P05LogH2_exact : hsum (q11EdgeS001G009082P05LogY ^ 2) 2 4 = q11EdgeS001G009082P05LogH2 := by
  have hBridge1 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt2 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge6 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge8 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P05LogH2 = N3.frac (223393270359297289598197755680805637303817093338102241656100308286069806688) (1112028964575540529284504291635569995534526299179353840777157635062263270065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P05LogH3 = N3.frac (22417714546984736044640627902952996590206612115735) (156168811446144744506002436861528331105618057198317) := rfl
  have hInt19 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156168811446144744506002436861528331105618057198317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (222405792915108105856900858327113999106905259835870768155431527012452654013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8809795861389474609681 : Int) * (22417714546984736044640627902952996590206612115735 : Int) * (222405792915108105856900858327113999106905259835870768155431527012452654013 : Int) = (197495488837836748259379470738327639382366700446294700133756254723430535 : Int) * 1424137065881463607081489 * 156168811446144744506002436861528331105618057198317 := rfl
  have hBridge23 : ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH3) = N3.frac (197495488837836748259379470738327639382366700446294700133756254723430535) (222405792915108105856900858327113999106905259835870768155431527012452654013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222405792915108105856900858327113999106905259835870768155431527012452654013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1112028964575540529284504291635569995534526299179353840777157635062263270065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 222405792915108105856900858327113999106905259835870768155431527012452654013 + (197495488837836748259379470738327639382366700446294700133756254723430535 : Int) * 5) * (1112028964575540529284504291635569995534526299179353840777157635062263270065 : Int) = (223393270359297289598197755680805637303817093338102241656100308286069806688 : Int) * 5 * 222405792915108105856900858327113999106905259835870768155431527012452654013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH3)) = N3.frac (223393270359297289598197755680805637303817093338102241656100308286069806688) (1112028964575540529284504291635569995534526299179353840777157635062263270065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1112028964575540529284504291635569995534526299179353840777157635062263270065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1112028964575540529284504291635569995534526299179353840777157635062263270065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (223393270359297289598197755680805637303817093338102241656100308286069806688 : Int) * 1112028964575540529284504291635569995534526299179353840777157635062263270065 = (223393270359297289598197755680805637303817093338102241656100308286069806688 : Int) * 1112028964575540529284504291635569995534526299179353840777157635062263270065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH3)) = q11EdgeS001G009082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 2 3 q11EdgeS001G009082P05LogH3 q11EdgeS001G009082P05LogH2 q11EdgeS001G009082P05LogH3_exact hBridge32
theorem q11EdgeS001G009082P05LogH1_exact : hsum (q11EdgeS001G009082P05LogY ^ 2) 1 5 = q11EdgeS001G009082P05LogH1 := by
  have hBridge1 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt2 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge6 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge8 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P05LogH1 = N3.frac (1589585814111833114212277610160545057444176218877736072731294006246297290808891449342950779839366369) (4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P05LogH2 = N3.frac (223393270359297289598197755680805637303817093338102241656100308286069806688) (1112028964575540529284504291635569995534526299179353840777157635062263270065) := rfl
  have hInt19 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1112028964575540529284504291635569995534526299179353840777157635062263270065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1583681666785812322457629799081889207345537817864525295477965983454476123028333509363698796069326785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8809795861389474609681 : Int) * (223393270359297289598197755680805637303817093338102241656100308286069806688 : Int) * (1583681666785812322457629799081889207345537817864525295477965983454476123028333509363698796069326785 : Int) = (1968049108673597251549270359551950032879467004403592417776007597273722593519313326417327923346528 : Int) * 1424137065881463607081489 * 1112028964575540529284504291635569995534526299179353840777157635062263270065 := rfl
  have hBridge23 : ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH2) = N3.frac (1968049108673597251549270359551950032879467004403592417776007597273722593519313326417327923346528) (1583681666785812322457629799081889207345537817864525295477965983454476123028333509363698796069326785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1583681666785812322457629799081889207345537817864525295477965983454476123028333509363698796069326785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1583681666785812322457629799081889207345537817864525295477965983454476123028333509363698796069326785 + (1968049108673597251549270359551950032879467004403592417776007597273722593519313326417327923346528 : Int) * 3) * (4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355 : Int) = (1589585814111833114212277610160545057444176218877736072731294006246297290808891449342950779839366369 : Int) * 3 * 1583681666785812322457629799081889207345537817864525295477965983454476123028333509363698796069326785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH2)) = N3.frac (1589585814111833114212277610160545057444176218877736072731294006246297290808891449342950779839366369) (4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1589585814111833114212277610160545057444176218877736072731294006246297290808891449342950779839366369 : Int) * 4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355 = (1589585814111833114212277610160545057444176218877736072731294006246297290808891449342950779839366369 : Int) * 4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH2)) = q11EdgeS001G009082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 1 4 q11EdgeS001G009082P05LogH2 q11EdgeS001G009082P05LogH1 q11EdgeS001G009082P05LogH2_exact hBridge32
theorem q11EdgeS001G009082P05LogH0_exact : hsum (q11EdgeS001G009082P05LogY ^ 2) 0 6 = q11EdgeS001G009082P05LogH0 := by
  have hBridge1 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt2 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge6 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge8 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G009082P05LogH0 = N3.frac (2260047737735441114377894591907352111087931480777848349685699795908804071091045448473923477362272241178939196323855076455628) (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G009082P05LogH1 = N3.frac (1589585814111833114212277610160545057444176218877736072731294006246297290808891449342950779839366369) (4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355) := rfl
  have hInt19 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8809795861389474609681 : Int) * (1589585814111833114212277610160545057444176218877736072731294006246297290808891449342950779839366369 : Int) * (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 : Int) = (4667975508828615358405241463072192969523668219205997858297512527396897526606838881903033231917572073788510163148211072763 : Int) * 1424137065881463607081489 * 4751045000357436967372889397245667622036613453593575886433897950363428369085000528091096388207980355 := rfl
  have hBridge23 : ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH1) = N3.frac (4667975508828615358405241463072192969523668219205997858297512527396897526606838881903033231917572073788510163148211072763) (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 + (4667975508828615358405241463072192969523668219205997858297512527396897526606838881903033231917572073788510163148211072763 : Int) * 1) * (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 : Int) = (2260047737735441114377894591907352111087931480777848349685699795908804071091045448473923477362272241178939196323855076455628 : Int) * 1 * 2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH1)) = N3.frac (2260047737735441114377894591907352111087931480777848349685699795908804071091045448473923477362272241178939196323855076455628) (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2260047737735441114377894591907352111087931480777848349685699795908804071091045448473923477362272241178939196323855076455628 : Int) * 2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 = (2260047737735441114377894591907352111087931480777848349685699795908804071091045448473923477362272241178939196323855076455628 : Int) * 2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G009082P05LogY ^ 2) * q11EdgeS001G009082P05LogH1)) = q11EdgeS001G009082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 0 5 q11EdgeS001G009082P05LogH1 q11EdgeS001G009082P05LogH0 q11EdgeS001G009082P05LogH1_exact hBridge32
theorem q11EdgeS001G009082P05LogP0_exact : (q11EdgeS001G009082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P05LogP0 := by
  have hBridge1 : q11EdgeS001G009082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G009082P05LogP1_exact : (q11EdgeS001G009082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P05LogP1 := by
  have hBridge1 : q11EdgeS001G009082P05LogP1 = N3.frac (8809795861389474609681) (1424137065881463607081489) := rfl
  have hBridge2 : q11EdgeS001G009082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt4 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge8 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge10 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8809795861389474609681 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1 * 1424137065881463607081489 := rfl
  have hBridge15 : (q11EdgeS001G009082P05LogP0 * (q11EdgeS001G009082P05LogY ^ 2)) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8809795861389474609681 : Int) * 1424137065881463607081489 = (8809795861389474609681 : Int) * 1424137065881463607081489 := rfl
  have hBridge19 : (q11EdgeS001G009082P05LogP0 * (q11EdgeS001G009082P05LogY ^ 2)) = q11EdgeS001G009082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 0 q11EdgeS001G009082P05LogP0 q11EdgeS001G009082P05LogP1 q11EdgeS001G009082P05LogP0_exact hBridge19
theorem q11EdgeS001G009082P05LogP2_exact : (q11EdgeS001G009082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P05LogP2 := by
  have hBridge1 : q11EdgeS001G009082P05LogP2 = N3.frac (77612503119355114929816219132268167298921761) (2028166382417464214363668011188679624748286457121) := rfl
  have hBridge2 : q11EdgeS001G009082P05LogP1 = N3.frac (8809795861389474609681) (1424137065881463607081489) := rfl
  have hBridge3 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt4 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge8 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge10 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge9.trans hBridge8
  have hInt11 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2028166382417464214363668011188679624748286457121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8809795861389474609681 : Int) * (8809795861389474609681 : Int) * (2028166382417464214363668011188679624748286457121 : Int) = (77612503119355114929816219132268167298921761 : Int) * 1424137065881463607081489 * 1424137065881463607081489 := rfl
  have hBridge15 : (q11EdgeS001G009082P05LogP1 * (q11EdgeS001G009082P05LogY ^ 2)) = N3.frac (77612503119355114929816219132268167298921761) (2028166382417464214363668011188679624748286457121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2028166382417464214363668011188679624748286457121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2028166382417464214363668011188679624748286457121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77612503119355114929816219132268167298921761 : Int) * 2028166382417464214363668011188679624748286457121 = (77612503119355114929816219132268167298921761 : Int) * 2028166382417464214363668011188679624748286457121 := rfl
  have hBridge19 : (q11EdgeS001G009082P05LogP1 * (q11EdgeS001G009082P05LogY ^ 2)) = q11EdgeS001G009082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 1 q11EdgeS001G009082P05LogP1 q11EdgeS001G009082P05LogP2 q11EdgeS001G009082P05LogP1_exact hBridge19
theorem q11EdgeS001G009082P05LogP3_exact : (q11EdgeS001G009082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P05LogP3 := by
  have hBridge1 : q11EdgeS001G009082P05LogP3 = N3.frac (683750308772972379856650461145846179467699788791599981917632168241) (2888386920975429946193517640611870118271496880985334651369240610551333169) := rfl
  have hBridge2 : q11EdgeS001G009082P05LogP2 = N3.frac (77612503119355114929816219132268167298921761) (2028166382417464214363668011188679624748286457121) := rfl
  have hBridge3 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt4 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge8 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge10 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge9.trans hBridge8
  have hInt11 : (2028166382417464214363668011188679624748286457121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2888386920975429946193517640611870118271496880985334651369240610551333169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77612503119355114929816219132268167298921761 : Int) * (8809795861389474609681 : Int) * (2888386920975429946193517640611870118271496880985334651369240610551333169 : Int) = (683750308772972379856650461145846179467699788791599981917632168241 : Int) * 2028166382417464214363668011188679624748286457121 * 1424137065881463607081489 := rfl
  have hBridge15 : (q11EdgeS001G009082P05LogP2 * (q11EdgeS001G009082P05LogY ^ 2)) = N3.frac (683750308772972379856650461145846179467699788791599981917632168241) (2888386920975429946193517640611870118271496880985334651369240610551333169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2888386920975429946193517640611870118271496880985334651369240610551333169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2888386920975429946193517640611870118271496880985334651369240610551333169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (683750308772972379856650461145846179467699788791599981917632168241 : Int) * 2888386920975429946193517640611870118271496880985334651369240610551333169 = (683750308772972379856650461145846179467699788791599981917632168241 : Int) * 2888386920975429946193517640611870118271496880985334651369240610551333169 := rfl
  have hBridge19 : (q11EdgeS001G009082P05LogP2 * (q11EdgeS001G009082P05LogY ^ 2)) = q11EdgeS001G009082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 2 q11EdgeS001G009082P05LogP2 q11EdgeS001G009082P05LogP3 q11EdgeS001G009082P05LogP2_exact hBridge19
theorem q11EdgeS001G009082P05LogP4_exact : (q11EdgeS001G009082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P05LogP4 := by
  have hBridge1 : q11EdgeS001G009082P05LogP4 = N3.frac (6023700640451907445357055653613279594304031879249459163852125260298873897118393199341121) (4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641) := rfl
  have hBridge2 : q11EdgeS001G009082P05LogP3 = N3.frac (683750308772972379856650461145846179467699788791599981917632168241) (2888386920975429946193517640611870118271496880985334651369240610551333169) := rfl
  have hBridge3 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt4 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge8 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge10 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge9.trans hBridge8
  have hInt11 : (2888386920975429946193517640611870118271496880985334651369240610551333169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (683750308772972379856650461145846179467699788791599981917632168241 : Int) * (8809795861389474609681 : Int) * (4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641 : Int) = (6023700640451907445357055653613279594304031879249459163852125260298873897118393199341121 : Int) * 2888386920975429946193517640611870118271496880985334651369240610551333169 * 1424137065881463607081489 := rfl
  have hBridge15 : (q11EdgeS001G009082P05LogP3 * (q11EdgeS001G009082P05LogY ^ 2)) = N3.frac (6023700640451907445357055653613279594304031879249459163852125260298873897118393199341121) (4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6023700640451907445357055653613279594304031879249459163852125260298873897118393199341121 : Int) * 4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641 = (6023700640451907445357055653613279594304031879249459163852125260298873897118393199341121 : Int) * 4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641 := rfl
  have hBridge19 : (q11EdgeS001G009082P05LogP3 * (q11EdgeS001G009082P05LogY ^ 2)) = q11EdgeS001G009082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 3 q11EdgeS001G009082P05LogP3 q11EdgeS001G009082P05LogP4 q11EdgeS001G009082P05LogP3_exact hBridge19
theorem q11EdgeS001G009082P05LogP5_exact : (q11EdgeS001G009082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P05LogP5 := by
  have hBridge1 : q11EdgeS001G009082P05LogP5 = N3.frac (53067572972502341837436868936081297350905845632733821975208237965306221991951784671009981254859448927847992401) (5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449) := rfl
  have hBridge2 : q11EdgeS001G009082P05LogP4 = N3.frac (6023700640451907445357055653613279594304031879249459163852125260298873897118393199341121) (4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641) := rfl
  have hBridge3 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt4 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge8 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge10 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge9.trans hBridge8
  have hInt11 : (4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6023700640451907445357055653613279594304031879249459163852125260298873897118393199341121 : Int) * (8809795861389474609681 : Int) * (5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449 : Int) = (53067572972502341837436868936081297350905845632733821975208237965306221991951784671009981254859448927847992401 : Int) * 4113458874768343694695142335277634304793604721726039728514197359622015903969697426918698171608641 * 1424137065881463607081489 := rfl
  have hBridge15 : (q11EdgeS001G009082P05LogP4 * (q11EdgeS001G009082P05LogY ^ 2)) = N3.frac (53067572972502341837436868936081297350905845632733821975208237965306221991951784671009981254859448927847992401) (5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53067572972502341837436868936081297350905845632733821975208237965306221991951784671009981254859448927847992401 : Int) * 5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449 = (53067572972502341837436868936081297350905845632733821975208237965306221991951784671009981254859448927847992401 : Int) * 5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449 := rfl
  have hBridge19 : (q11EdgeS001G009082P05LogP4 * (q11EdgeS001G009082P05LogY ^ 2)) = q11EdgeS001G009082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 4 q11EdgeS001G009082P05LogP4 q11EdgeS001G009082P05LogP5 q11EdgeS001G009082P05LogP4_exact hBridge19
theorem q11EdgeS001G009082P05LogP6_exact : (q11EdgeS001G009082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P05LogP6 := by
  have hBridge1 : q11EdgeS001G009082P05LogP6 = N3.frac (467514484747135070202441797334882647843879600479391504471490623230619385042477414336183139206861330746587641547177603032678929034081) (8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561) := rfl
  have hBridge2 : q11EdgeS001G009082P05LogP5 = N3.frac (53067572972502341837436868936081297350905845632733821975208237965306221991951784671009981254859448927847992401) (5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449) := rfl
  have hBridge3 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hInt4 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge8 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge10 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge9.trans hBridge8
  have hInt11 : (5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53067572972502341837436868936081297350905845632733821975208237965306221991951784671009981254859448927847992401 : Int) * (8809795861389474609681 : Int) * (8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561 : Int) = (467514484747135070202441797334882647843879600479391504471490623230619385042477414336183139206861330746587641547177603032678929034081 : Int) * 5858129252536655841609063247907220566541318993658811303447798138653005645621918466472780374364557582091300483534303546449 * 1424137065881463607081489 := rfl
  have hBridge15 : (q11EdgeS001G009082P05LogP5 * (q11EdgeS001G009082P05LogY ^ 2)) = N3.frac (467514484747135070202441797334882647843879600479391504471490623230619385042477414336183139206861330746587641547177603032678929034081) (8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467514484747135070202441797334882647843879600479391504471490623230619385042477414336183139206861330746587641547177603032678929034081 : Int) * 8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561 = (467514484747135070202441797334882647843879600479391504471490623230619385042477414336183139206861330746587641547177603032678929034081 : Int) * 8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561 := rfl
  have hBridge19 : (q11EdgeS001G009082P05LogP5 * (q11EdgeS001G009082P05LogY ^ 2)) = q11EdgeS001G009082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05LogY ^ 2) 5 q11EdgeS001G009082P05LogP5 q11EdgeS001G009082P05LogP6 q11EdgeS001G009082P05LogP5_exact hBridge19
def q11EdgeS001G009082P05LogPositive : QI := ⟨((467718919389 : Rat) / 549755813888), ((233859459695 : Rat) / 274877906944)⟩
theorem q11EdgeS001G009082P05LogPositive_exact : logPos q11EdgeS001G009082P05LogArgument q11EdgeS001G009082P05LogK = q11EdgeS001G009082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G009082P05LogArgument q11EdgeS001G009082P05LogK q11EdgeS001G009082P05LogDown q11EdgeS001G009082P05LogUp q11EdgeS001G009082P05LogY q11EdgeS001G009082P05LogH0 q11EdgeS001G009082P05LogP6 q11EdgeS001G009082P05LogPositive
    q11EdgeS001G009082P05LogDown_exact q11EdgeS001G009082P05LogUp_exact q11EdgeS001G009082P05LogY_exact q11EdgeS001G009082P05LogH0_exact q11EdgeS001G009082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P05LogDown = N3.frac (643616326679) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G009082P05LogUp = N3.frac (1287232653359) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082P05LogY = N3.frac (93860512791) (1193372140567) := rfl
  have hBridge7 : q11EdgeS001G009082P05LogH0 = N3.frac (2260047737735441114377894591907352111087931480777848349685699795908804071091045448473923477362272241178939196323855076455628) (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865) := rfl
  have hBridge8 : q11EdgeS001G009082P05LogP6 = N3.frac (467514484747135070202441797334882647843879600479391504471490623230619385042477414336183139206861330746587641547177603032678929034081) (8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (643616326679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643616326678 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G009082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1193372140567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193372140566 rfl
  have hInt15 : (0 : Int) * 1193372140567 ≤ (93860512791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93860512791 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G009082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93860512791 : Int) * (2260047737735441114377894591907352111087931480777848349685699795908804071091045448473923477362272241178939196323855076455628 : Int) * (2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455 : Int) = (212129239595987984090093669351369747909709645677280805655132866523684393984153944642049025976916752634000059356366459582093754837937748 : Int) * 1193372140567 * 2255379762226612499019489350444279918118407812558642351827402283381407173564438609592020444130354669105150686160706865382865 := rfl
  have hBridge21 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogH0) = N3.frac (212129239595987984090093669351369747909709645677280805655132866523684393984153944642049025976916752634000059356366459582093754837937748) (2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (212129239595987984090093669351369747909709645677280805655132866523684393984153944642049025976916752634000059356366459582093754837937748 : Int) * (2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455 : Int) = (424258479191975968180187338702739495819419291354561611310265733047368787968307889284098051953833505268000118712732919164187509675875496 : Int) * 1 * 2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogH0)) = N3.frac (424258479191975968180187338702739495819419291354561611310265733047368787968307889284098051953833505268000118712732919164187509675875496) (2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9956040039786849912674609378004015694935504696526277259579509356021481707972612401584899568294212647020460083396680291183625422120058573203534542844093852087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93860512791 : Int) * (467514484747135070202441797334882647843879600479391504471490623230619385042477414336183139206861330746587641547177603032678929034081 : Int) * (9956040039786849912674609378004015694935504696526277259579509356021481707972612401584899568294212647020460083396680291183625422120058573203534542844093852087 : Int) = (43881149275586245657340971278183782478434409811859896037343079336574112532632005426629924311644141529503370909041386439397481009599540975430071 : Int) * 1193372140567 * 8342779005261924596874783863796261612210106029794819192515963104237485071396051164813801131510232345003594891849613639802999329573554443239582561 := rfl
  have hBridge31 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) = N3.frac (43881149275586245657340971278183782478434409811859896037343079336574112532632005426629924311644141529503370909041386439397481009599540975430071) (9956040039786849912674609378004015694935504696526277259579509356021481707972612401584899568294212647020460083396680291183625422120058573203534542844093852087) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1193372140567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (93860512791 : Int) * (93860512791 : Int) * (1424137065881463607081489 : Int) = (8809795861389474609681 : Int) * 1193372140567 * 1193372140567 := rfl
  have hBridge36 : (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) = N3.frac (8809795861389474609681) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G009082P05LogY ^ 2) = (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogY) := pow_two q11EdgeS001G009082P05LogY
  have hBridge38 : (q11EdgeS001G009082P05LogY ^ 2) = N3.frac (8809795861389474609681) (1424137065881463607081489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1424137065881463607081489 - (8809795861389474609681 : Int) * 1) * (1424137065881463607081489 : Int) = (1415327270020074132471808 : Int) * 1 * 1424137065881463607081489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2)) = N3.frac (1415327270020074132471808) (1424137065881463607081489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9956040039786849912674609378004015694935504696526277259579509356021481707972612401584899568294212647020460083396680291183625422120058573203534542844093852087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1424137065881463607081489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9894451389059573225815801938023778905975850580684544812273569937935859581906495953467262207155099630335638852577036950544977022059820734163171036504537432064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1415327270020074132471808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (43881149275586245657340971278183782478434409811859896037343079336574112532632005426629924311644141529503370909041386439397481009599540975430071 : Int) * 1424137065881463607081489 * (9894451389059573225815801938023778905975850580684544812273569937935859581906495953467262207155099630335638852577036950544977022059820734163171036504537432064 : Int) = (43881149275586245657340971278183782478434409811859896037343079336574112532632005426629924311644141529503370909041386439397481009599540975430071 : Int) * 9956040039786849912674609378004015694935504696526277259579509356021481707972612401584899568294212647020460083396680291183625422120058573203534542844093852087 * (1415327270020074132471808 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) / ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2))) = N3.frac (43881149275586245657340971278183782478434409811859896037343079336574112532632005426629924311644141529503370909041386439397481009599540975430071) (9894451389059573225815801938023778905975850580684544812273569937935859581906495953467262207155099630335638852577036950544977022059820734163171036504537432064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9894451389059573225815801938023778905975850580684544812273569937935859581906495953467262207155099630335638852577036950544977022059820734163171036504537432064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4947225694529786612907900969011889452987925290342272406136784968967929790953247976733631103577549815167819426288518475272488511029910367081585518252268716032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (43881149275586245657340971278183782478434409811859896037343079336574112532632005426629924311644141529503370909041386439397481009599540975430071 : Int) * (4947225694529786612907900969011889452987925290342272406136784968967929790953247976733631103577549815167819426288518475272488511029910367081585518252268716032 : Int) = (43881149275586245657340971278183782478434409811859896037343079336574112532632005426629924311644141529503370909041386439397481009599540975430071 : Int) * 1 * 9894451389059573225815801938023778905975850580684544812273569937935859581906495953467262207155099630335638852577036950544977022059820734163171036504537432064 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) / ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2)))) = N3.frac (43881149275586245657340971278183782478434409811859896037343079336574112532632005426629924311644141529503370909041386439397481009599540975430071) (4947225694529786612907900969011889452987925290342272406136784968967929790953247976733631103577549815167819426288518475272488511029910367081585518252268716032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G009082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G009082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G009082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G009082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1287232653359 : Int) * 549755813888 - (643616326679 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G009082P05LogUp - q11EdgeS001G009082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287232653358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (643616326679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1287232653358 : Int) = (1 : Int) * 1099511627776 * (643616326679 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G009082P05LogUp - q11EdgeS001G009082P05LogDown) / q11EdgeS001G009082P05LogDown) = N3.frac (1) (1287232653358) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4947225694529786612907900969011889452987925290342272406136784968967929790953247976733631103577549815167819426288518475272488511029910367081585518252268716032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((424258479191975968180187338702739495819419291354561611310265733047368787968307889284098051953833505268000118712732919164187509675875496 : Int) * 4947225694529786612907900969011889452987925290342272406136784968967929790953247976733631103577549815167819426288518475272488511029910367081585518252268716032 - (43881149275586245657340971278183782478434409811859896037343079336574112532632005426629924311644141529503370909041386439397481009599540975430071 : Int) * 2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455) * (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 : Int) = (300232297568806992689358368121121078804198123202516239974285448205760232588324193836621710569920307213492552887698643668359949339880718710100155420436928431049 : Int) * 2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455 * 4947225694529786612907900969011889452987925290342272406136784968967929790953247976733631103577549815167819426288518475272488511029910367081585518252268716032 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) / ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2))))) = N3.frac (300232297568806992689358368121121078804198123202516239974285448205760232588324193836621710569920307213492552887698643668359949339880718710100155420436928431049) (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G009082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((300232297568806992689358368121121078804198123202516239974285448205760232588324193836621710569920307213492552887698643668359949339880718710100155420436928431049 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320) * (181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000 : Int) = (154538839449431128092891512652109217185006594930819321740928934376439441902282788803795517201659127696910930342563728543098752164180445078598117844711880698008258948611784569 : Int) * 1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) / ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2))))) + ((q11EdgeS001G009082P05LogK : Rat) * L2.lo)) = N3.frac (154538839449431128092891512652109217185006594930819321740928934376439441902282788803795517201659127696910930342563728543098752164180445078598117844711880698008258948611784569) (181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4947225694529786612907900969011889452987925290342272406136784968967929790953247976733631103577549815167819426288518475272488511029910367081585518252268716032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((424258479191975968180187338702739495819419291354561611310265733047368787968307889284098051953833505268000118712732919164187509675875496 : Int) * 4947225694529786612907900969011889452987925290342272406136784968967929790953247976733631103577549815167819426288518475272488511029910367081585518252268716032 + (43881149275586245657340971278183782478434409811859896037343079336574112532632005426629924311644141529503370909041386439397481009599540975430071 : Int) * 2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455) * (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 : Int) = (300232297568840781174300569530277231352082324715024634469840580325708986759413355903271837214098812255212518876676361263959911207439054770477547066988009585719 : Int) * 2691507374639864048088125194790950738345895818238963128615650187045893409605203398838490655974267382250916656748691574907762317053184455 * 4947225694529786612907900969011889452987925290342272406136784968967929790953247976733631103577549815167819426288518475272488511029910367081585518252268716032 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) / ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2))))) = N3.frac (300232297568840781174300569530277231352082324715024634469840580325708986759413355903271837214098812255212518876676361263959911207439054770477547066988009585719) (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287232653358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((300232297568840781174300569530277231352082324715024634469840580325708986759413355903271837214098812255212518876676361263959911207439054770477547066988009585719 : Int) * 1287232653358 + (1 : Int) * 1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320) * (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 : Int) = (300232297570320453001631262120923588988892662376201296956260997215354306350727070469077441165387050559649135250990245156024844072081560161617977188828724296759 : Int) * 1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 * 1287232653358 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) / ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2))))) + ((q11EdgeS001G009082P05LogUp - q11EdgeS001G009082P05LogDown) / q11EdgeS001G009082P05LogDown)) = N3.frac (300232297570320453001631262120923588988892662376201296956260997215354306350727070469077441165387050559649135250990245156024844072081560161617977188828724296759) (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G009082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((300232297570320453001631262120923588988892662376201296956260997215354306350727070469077441165387050559649135250990245156024844072081560161617977188828724296759 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320) * (181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000 : Int) = (154538839449575462915944641456525537797977336302618279033616913144442509742741233289031530954118057122837046364499092137774245901527277455507157327318607473848675897362006151 : Int) * 1904681892393967845969541873069577439400351236781774876362662213052652969517000471042447974877356678839610479121079612979908076746515491326410424527123455672320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) / ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2))))) + ((q11EdgeS001G009082P05LogUp - q11EdgeS001G009082P05LogDown) / q11EdgeS001G009082P05LogDown)) + ((q11EdgeS001G009082P05LogK : Rat) * L2.hi)) = N3.frac (154538839449575462915944641456525537797977336302618279033616913144442509742741233289031530954118057122837046364499092137774245901527277455507157327318607473848675897362006151) (181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935437838778 : Int) * 181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000 ≤ (154538839449431128092891512652109217185006594930819321740928934376439441902282788803795517201659127696910930342563728543098752164180445078598117844711880698008258948611784569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165607170040793135878273892175183892329397212289457462323775489542514181517349101302092179790995255868598110855480341365657990213090557241082451668456581679861586957428588544 rfl
  have hInt114 : (154538839449431128092891512652109217185006594930819321740928934376439441902282788803795517201659127696910930342563728543098752164180445078598117844711880698008258948611784569 : Int) * 1099511627776 < ((935437838778 : Int)+1) * 181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16037450129224854803330671830627554756970512775943126318598760206922480156864353043844402285779024568834223960601622457651724747629075034156579601296250320138413042571411455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) / ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2))))) + ((q11EdgeS001G009082P05LogK : Rat) * L2.lo))) = N3.frac (935437838778) 1099511627776 := root129_rdn_cert (935437838778 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935437838780 : Int)-1) * 181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000 < (154538839449575462915944641456525537797977336302618279033616913144442509742741233289031530954118057122837046364499092137774245901527277455507157327318607473848675897362006151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142660366110681727070250742917534390011208241526922471355781426017298885889915527459795013400550019018751123879461183189057745465048081975418417350284859410756887422934450175 rfl
  have hInt118 : (154538839449575462915944641456525537797977336302618279033616913144442509742741233289031530954118057122837046364499092137774245901527277455507157327318607473848675897362006151 : Int) * 1099511627776 ≤ (935437838780 : Int) * 181644620170017990681604564005811447086367725065400588642374249749436661674213454345936582076774280437432334816081963823309714960719632275239031269752832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38984254059336263611353821088277057075159483538478117286592823732137775784297926886141568676224261418681210936620780634251969495671550299820613919467972589243112577065549824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) / ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2))))) + ((q11EdgeS001G009082P05LogUp - q11EdgeS001G009082P05LogDown) / q11EdgeS001G009082P05LogDown)) + ((q11EdgeS001G009082P05LogK : Rat) * L2.hi))) = N3.frac (935437838780) 1099511627776 := root129_rup_cert (935437838780 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G009082P05LogPositive.lo = N3.frac (467718919389) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G009082P05LogPositive.hi = N3.frac (233859459695) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935437838778 : Int) * 549755813888 = (467718919389 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) / ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2))))) + ((q11EdgeS001G009082P05LogK : Rat) * L2.lo))) = q11EdgeS001G009082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935437838780 : Int) * 274877906944 = (233859459695 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G009082P05LogY * q11EdgeS001G009082P05LogP6) / ((1 : Rat) - (q11EdgeS001G009082P05LogY ^ 2))))) + ((q11EdgeS001G009082P05LogUp - q11EdgeS001G009082P05LogDown) / q11EdgeS001G009082P05LogDown)) + ((q11EdgeS001G009082P05LogK : Rat) * L2.hi))) = q11EdgeS001G009082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G009082P05LogValue : QI := ⟨((467718919389 : Rat) / 549755813888), ((233859459695 : Rat) / 274877906944)⟩
theorem q11EdgeS001G009082P05LogValue_exact : logI q11EdgeS001G009082P05LogArgument = q11EdgeS001G009082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G009082P05LogArgument q11EdgeS001G009082P05LogK q11EdgeS001G009082P05LogPositive q11EdgeS001G009082P05LogValue q11EdgeS001G009082P05LogK_exact q11EdgeS001G009082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P05LogArgument = N3.frac (14676399873241971112686475948931713595478329) (6268048076784730589577862169972671506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6268048076784730589577862169972671506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6268048076784730589577862169972671506249999 rfl
  have hInt7 : (0 : Int) * 6268048076784730589577862169972671506250000 < (14676399873241971112686475948931713595478329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14676399873241971112686475948931713595478328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G009082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P05LogPositive.lo = N3.frac (467718919389) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G009082P05LogPositive.hi = N3.frac (233859459695) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G009082P05LogValue.lo = N3.frac (467718919389) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G009082P05LogValue.hi = N3.frac (233859459695) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (467718919389 : Int) * 549755813888 = (467718919389 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G009082P05LogPositive.lo = q11EdgeS001G009082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (233859459695 : Int) * 274877906944 = (233859459695 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G009082P05LogPositive.hi = q11EdgeS001G009082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G009082P05AtanMagnitude : Rat := ((3824802090018117775573 : Rat) / 217459985825000000000)
def q11EdgeS001G009082P05AtanReduced : Rat := ((217459985825000000000 : Rat) / 3824802090018117775573)
def q11EdgeS001G009082P05AtanRatio : Rat := ((217459985825000000000 : Rat) / 3824802090018117775573)
def q11EdgeS001G009082P05AtanDown : Rat := ((31256490841 : Rat) / 549755813888)
def q11EdgeS001G009082P05AtanUp : Rat := ((62512981683 : Rat) / 1099511627776)
def q11EdgeS001G009082P05AtanIndex : Nat := 0
theorem q11EdgeS001G009082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G009082P05AtanArgument = q11EdgeS001G009082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G009082P05AtanArgument = N3.frac (3824802090018117775573) (217459985825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (217459985825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217459985824999999999 rfl
  have hInt5 : (0 : Int) * 217459985825000000000 ≤ (3824802090018117775573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3824802090018117775573 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G009082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G009082P05AtanMagnitude = N3.frac (3824802090018117775573) (217459985825000000000) := rfl
  have hInt8 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3824802090018117775573 : Int) * 217459985825000000000 = (3824802090018117775573 : Int) * 217459985825000000000 := rfl
  have hBridge11 : q11EdgeS001G009082P05AtanArgument = q11EdgeS001G009082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G009082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G009082P05AtanMagnitude = q11EdgeS001G009082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G009082P05AtanMagnitude = N3.frac (3824802090018117775573) (217459985825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (217459985825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217459985824999999999 rfl
  have hInt5 : (1 : Int) * 217459985825000000000 < (3824802090018117775573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3607342104193117775572 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G009082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (217459985825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3824802090018117775573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3824802090018117775573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 217459985825000000000 * (3824802090018117775573 : Int) = (217459985825000000000 : Int) * 1 * (3824802090018117775573 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G009082P05AtanMagnitude) = N3.frac (217459985825000000000) (3824802090018117775573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G009082P05AtanReduced = N3.frac (217459985825000000000) (3824802090018117775573) := rfl
  have hInt14 : (3824802090018117775573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3824802090018117775573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (217459985825000000000 : Int) * 3824802090018117775573 = (217459985825000000000 : Int) * 3824802090018117775573 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G009082P05AtanMagnitude) = q11EdgeS001G009082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G009082P05AtanIndex_exact : atIdx q11EdgeS001G009082P05AtanReduced = q11EdgeS001G009082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G009082P05AtanReduced = N3.frac (217459985825000000000) (3824802090018117775573) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3824802090018117775573 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3824802090018117775572 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (217459985825000000000 : Int) * 8 < (1 : Int) * 3824802090018117775573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2085122203418117775572 rfl
  have hBridge13 : q11EdgeS001G009082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G009082P05AtanIndex]
theorem q11EdgeS001G009082P05AtanRatio_exact : (q11EdgeS001G009082P05AtanReduced - (q11EdgeS001G009082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G009082P05AtanReduced * ((q11EdgeS001G009082P05AtanIndex : Rat) / 4)) = q11EdgeS001G009082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G009082P05AtanReduced = N3.frac (217459985825000000000) (3824802090018117775573) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G009082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G009082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G009082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G009082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3824802090018117775573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3824802090018117775573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((217459985825000000000 : Int) * 1 - (0 : Int) * 3824802090018117775573) * (3824802090018117775573 : Int) = (217459985825000000000 : Int) * 3824802090018117775573 * 1 := rfl
  have hBridge16 : (q11EdgeS001G009082P05AtanReduced - ((q11EdgeS001G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (217459985825000000000) (3824802090018117775573) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3824802090018117775573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217459985825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3824802090018117775573 * 1 := rfl
  have hBridge22 : (q11EdgeS001G009082P05AtanReduced * ((q11EdgeS001G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G009082P05AtanReduced * ((q11EdgeS001G009082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3824802090018117775573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3824802090018117775573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (217459985825000000000 : Int) * 1 * (3824802090018117775573 : Int) = (217459985825000000000 : Int) * 3824802090018117775573 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P05AtanReduced - ((q11EdgeS001G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P05AtanReduced * ((q11EdgeS001G009082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (217459985825000000000) (3824802090018117775573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G009082P05AtanRatio = N3.frac (217459985825000000000) (3824802090018117775573) := rfl
  have hInt35 : (3824802090018117775573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3824802090018117775573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (217459985825000000000 : Int) * 3824802090018117775573 = (217459985825000000000 : Int) * 3824802090018117775573 := rfl
  have hBridge38 : ((q11EdgeS001G009082P05AtanReduced - ((q11EdgeS001G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G009082P05AtanReduced * ((q11EdgeS001G009082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G009082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G009082P05AtanDown_exact : rdn q11EdgeS001G009082P05AtanRatio = q11EdgeS001G009082P05AtanDown := by
  have hBridge1 : q11EdgeS001G009082P05AtanRatio = N3.frac (217459985825000000000) (3824802090018117775573) := rfl
  have hInt2 : 0 < (3824802090018117775573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62512981682 : Int) * 3824802090018117775573 ≤ (217459985825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13724722686463946214 rfl
  have hInt4 : (217459985825000000000 : Int) * 1099511627776 < ((62512981682 : Int)+1) * 3824802090018117775573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811077367331653829358 rfl
  have hBridge5 : (rdn q11EdgeS001G009082P05AtanRatio) = N3.frac (62512981682) 1099511627776 := root129_rdn_cert (62512981682 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62512981682 : Int) * 549755813888 = (31256490841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G009082P05AtanRatio) = q11EdgeS001G009082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G009082P05AtanUp_exact : rup q11EdgeS001G009082P05AtanRatio = q11EdgeS001G009082P05AtanUp := by
  have hBridge1 : q11EdgeS001G009082P05AtanRatio = N3.frac (217459985825000000000) (3824802090018117775573) := rfl
  have hInt2 : 0 < (3824802090018117775573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62512981683 : Int)-1) * 3824802090018117775573 < (217459985825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13724722686463946213 rfl
  have hInt4 : (217459985825000000000 : Int) * 1099511627776 ≤ (62512981683 : Int) * 3824802090018117775573 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3811077367331653829359 rfl
  have hBridge5 : (rup q11EdgeS001G009082P05AtanRatio) = N3.frac (62512981683) 1099511627776 := root129_rup_cert (62512981683 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G009082P05AtanUp = N3.frac (62512981683) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62512981683 : Int) * 1099511627776 = (62512981683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G009082P05AtanRatio) = q11EdgeS001G009082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G009082P05AtanH0 : Rat := ((8728392096453414259688851699985302677553408177358027448534800135341195726156038679956330536385721050215377627974308593717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G009082P05AtanH1 : Rat := ((9618324802799936062252586756116255663770627265293890388905190906885788222366164680271544742932603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G009082P05AtanH2 : Rat := ((19087577820297464555918200104302958581041878869030915828756403734512194517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G009082P05AtanH3 : Rat := ((9020365681864495369388888222148784739030669667679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G009082P05AtanH4 : Rat := ((3315753289962988578456455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G009082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G009082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G009082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G009082P05AtanP1 : Rat := ((976968219693516887281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G009082P05AtanP2 : Rat := ((954466902291119877907650318021927259572961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G009082P05AtanP3 : Rat := ((932483830287741321724610402686804285463723138890101422032409041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G009082P05AtanP4 : Rat := ((911007067569206180039017265596372586734845651298604649940607996415576009816082307521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G009082P05AtanP5 : Rat := ((890024952931298806748099561508705828089377547666161169424181682320726777363892729168509378305059735540401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G009082P05AtanP6 : Rat := ((869526093748097159544848895338292851623198021641245696577545334062833577920500217469881134381624027888298066960562949938539681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G009082P05AtanH6_exact : hsum (-q11EdgeS001G009082P05AtanDown ^ 2) 6 0 = q11EdgeS001G009082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge8 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (-976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G009082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G009082P05AtanH5_exact : hsum (-q11EdgeS001G009082P05AtanDown ^ 2) 5 1 = q11EdgeS001G009082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge8 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (-976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-976968219693516887281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH6)) = q11EdgeS001G009082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P05AtanDown ^ 2) 5 0 q11EdgeS001G009082P05AtanH6 q11EdgeS001G009082P05AtanH5 q11EdgeS001G009082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6dbc03ac699ea0c0 : q11EdgeS001G009082P05AtanH4 = N3.frac (3315753289962988578456455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanH4_exact : hsum (-q11EdgeS001G009082P05AtanDown ^ 2) 4 2 = q11EdgeS001G009082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge8 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (-976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P05AtanH4 = N3.frac (3315753289962988578456455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6dbc03ac699ea0c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-976968219693516887281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-976968219693516887281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH5) = N3.frac (-976968219693516887281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-976968219693516887281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315753289962988578456455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH5)) = N3.frac (3315753289962988578456455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315753289962988578456455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315753289962988578456455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH5)) = q11EdgeS001G009082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P05AtanDown ^ 2) 4 1 q11EdgeS001G009082P05AtanH5 q11EdgeS001G009082P05AtanH4 q11EdgeS001G009082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4d44da245b46905f : q11EdgeS001G009082P05AtanH3 = N3.frac (9020365681864495369388888222148784739030669667679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanH3_exact : hsum (-q11EdgeS001G009082P05AtanDown ^ 2) 3 3 = q11EdgeS001G009082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge8 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (-976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P05AtanH3 = N3.frac (9020365681864495369388888222148784739030669667679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4d44da245b46905f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P05AtanH4 = N3.frac (3315753289962988578456455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6dbc03ac699ea0c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-976968219693516887281 : Int) * (3315753289962988578456455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3239385588638062428058811469030920727201848855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH4) = N3.frac (-3239385588638062428058811469030920727201848855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3239385588638062428058811469030920727201848855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9020365681864495369388888222148784739030669667679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH4)) = N3.frac (9020365681864495369388888222148784739030669667679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9020365681864495369388888222148784739030669667679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9020365681864495369388888222148784739030669667679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH4)) = q11EdgeS001G009082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P05AtanDown ^ 2) 3 2 q11EdgeS001G009082P05AtanH4 q11EdgeS001G009082P05AtanH3 q11EdgeS001G009082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7854f335f32219e3 : q11EdgeS001G009082P05AtanH2 = N3.frac (19087577820297464555918200104302958581041878869030915828756403734512194517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanH2_exact : hsum (-q11EdgeS001G009082P05AtanDown ^ 2) 2 4 = q11EdgeS001G009082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge8 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (-976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P05AtanH2 = N3.frac (19087577820297464555918200104302958581041878869030915828756403734512194517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7854f335f32219e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P05AtanH3 = N3.frac (9020365681864495369388888222148784739030669667679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4d44da245b46905f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-976968219693516887281 : Int) * (9020365681864495369388888222148784739030669667679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8812610601195652570188629185791194630519040365079140430822682771890799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH3) = N3.frac (-8812610601195652570188629185791194630519040365079140430822682771890799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8812610601195652570188629185791194630519040365079140430822682771890799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19087577820297464555918200104302958581041878869030915828756403734512194517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH3)) = N3.frac (19087577820297464555918200104302958581041878869030915828756403734512194517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19087577820297464555918200104302958581041878869030915828756403734512194517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19087577820297464555918200104302958581041878869030915828756403734512194517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH3)) = q11EdgeS001G009082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P05AtanDown ^ 2) 2 3 q11EdgeS001G009082P05AtanH3 q11EdgeS001G009082P05AtanH2 q11EdgeS001G009082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3316b49b4396c1b : q11EdgeS001G009082P05AtanH1 = N3.frac (9618324802799936062252586756116255663770627265293890388905190906885788222366164680271544742932603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanH1_exact : hsum (-q11EdgeS001G009082P05AtanDown ^ 2) 1 5 = q11EdgeS001G009082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge8 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (-976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P05AtanH1 = N3.frac (9618324802799936062252586756116255663770627265293890388905190906885788222366164680271544742932603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b3316b49b4396c1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P05AtanH2 = N3.frac (19087577820297464555918200104302958581041878869030915828756403734512194517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7854f335f32219e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-976968219693516887281 : Int) * (19087577820297464555918200104302958581041878869030915828756403734512194517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-18647956921357473553077582265903290784543528932414100504313222155867181058209676277366235238277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH2) = N3.frac (-18647956921357473553077582265903290784543528932414100504313222155867181058209676277366235238277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-18647956921357473553077582265903290784543528932414100504313222155867181058209676277366235238277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9618324802799936062252586756116255663770627265293890388905190906885788222366164680271544742932603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH2)) = N3.frac (9618324802799936062252586756116255663770627265293890388905190906885788222366164680271544742932603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9618324802799936062252586756116255663770627265293890388905190906885788222366164680271544742932603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9618324802799936062252586756116255663770627265293890388905190906885788222366164680271544742932603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH2)) = q11EdgeS001G009082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P05AtanDown ^ 2) 1 4 q11EdgeS001G009082P05AtanH2 q11EdgeS001G009082P05AtanH1 q11EdgeS001G009082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21ad05ab8d59bfef : q11EdgeS001G009082P05AtanH0 = N3.frac (8728392096453414259688851699985302677553408177358027448534800135341195726156038679956330536385721050215377627974308593717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanH0_exact : hsum (-q11EdgeS001G009082P05AtanDown ^ 2) 0 6 = q11EdgeS001G009082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge8 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (-976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G009082P05AtanH0 = N3.frac (8728392096453414259688851699985302677553408177358027448534800135341195726156038679956330536385721050215377627974308593717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21ad05ab8d59bfef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G009082P05AtanH1 = N3.frac (9618324802799936062252586756116255663770627265293890388905190906885788222366164680271544742932603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b3316b49b4396c1b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-976968219693516887281 : Int) * (9618324802799936062252586756116255663770627265293890388905190906885788222366164680271544742932603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-9396797659025450426148232622545119861074803260390004549413409984335533891182745230897148297557842289900195156130922443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH1) = N3.frac (-9396797659025450426148232622545119861074803260390004549413409984335533891182745230897148297557842289900195156130922443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-9396797659025450426148232622545119861074803260390004549413409984335533891182745230897148297557842289900195156130922443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728392096453414259688851699985302677553408177358027448534800135341195726156038679956330536385721050215377627974308593717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH1)) = N3.frac (8728392096453414259688851699985302677553408177358027448534800135341195726156038679956330536385721050215377627974308593717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8728392096453414259688851699985302677553408177358027448534800135341195726156038679956330536385721050215377627974308593717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728392096453414259688851699985302677553408177358027448534800135341195726156038679956330536385721050215377627974308593717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G009082P05AtanDown ^ 2)) * q11EdgeS001G009082P05AtanH1)) = q11EdgeS001G009082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G009082P05AtanDown ^ 2) 0 5 q11EdgeS001G009082P05AtanH1 q11EdgeS001G009082P05AtanH0 q11EdgeS001G009082P05AtanH1_exact hBridge33
theorem q11EdgeS001G009082P05AtanP0_exact : (q11EdgeS001G009082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G009082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G009082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G009082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bd00b0d92561af7b : q11EdgeS001G009082P05AtanP1 = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanP1_exact : (q11EdgeS001G009082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G009082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G009082P05AtanP1 = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bd00b0d92561af7b
  have hBridge2 : q11EdgeS001G009082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge10 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (976968219693516887281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P05AtanP0 * (q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (976968219693516887281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (976968219693516887281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P05AtanP0 * (q11EdgeS001G009082P05AtanDown ^ 2)) = q11EdgeS001G009082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05AtanDown ^ 2) 0 q11EdgeS001G009082P05AtanP0 q11EdgeS001G009082P05AtanP1 q11EdgeS001G009082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d35de350ea29b663 : q11EdgeS001G009082P05AtanP2 = N3.frac (954466902291119877907650318021927259572961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanP2_exact : (q11EdgeS001G009082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G009082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G009082P05AtanP2 = N3.frac (954466902291119877907650318021927259572961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d35de350ea29b663
  have hBridge2 : q11EdgeS001G009082P05AtanP1 = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bd00b0d92561af7b
  have hBridge3 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge10 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (976968219693516887281 : Int) * (976968219693516887281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (954466902291119877907650318021927259572961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P05AtanP1 * (q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (954466902291119877907650318021927259572961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (954466902291119877907650318021927259572961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (954466902291119877907650318021927259572961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P05AtanP1 * (q11EdgeS001G009082P05AtanDown ^ 2)) = q11EdgeS001G009082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05AtanDown ^ 2) 1 q11EdgeS001G009082P05AtanP1 q11EdgeS001G009082P05AtanP2 q11EdgeS001G009082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_29047243fd7a2606 : q11EdgeS001G009082P05AtanP3 = N3.frac (932483830287741321724610402686804285463723138890101422032409041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanP3_exact : (q11EdgeS001G009082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G009082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G009082P05AtanP3 = N3.frac (932483830287741321724610402686804285463723138890101422032409041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_29047243fd7a2606
  have hBridge2 : q11EdgeS001G009082P05AtanP2 = N3.frac (954466902291119877907650318021927259572961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d35de350ea29b663
  have hBridge3 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge10 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (954466902291119877907650318021927259572961 : Int) * (976968219693516887281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (932483830287741321724610402686804285463723138890101422032409041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P05AtanP2 * (q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (932483830287741321724610402686804285463723138890101422032409041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (932483830287741321724610402686804285463723138890101422032409041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (932483830287741321724610402686804285463723138890101422032409041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P05AtanP2 * (q11EdgeS001G009082P05AtanDown ^ 2)) = q11EdgeS001G009082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05AtanDown ^ 2) 2 q11EdgeS001G009082P05AtanP2 q11EdgeS001G009082P05AtanP3 q11EdgeS001G009082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_be85692d0730c4c9 : q11EdgeS001G009082P05AtanP4 = N3.frac (911007067569206180039017265596372586734845651298604649940607996415576009816082307521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanP4_exact : (q11EdgeS001G009082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G009082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G009082P05AtanP4 = N3.frac (911007067569206180039017265596372586734845651298604649940607996415576009816082307521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_be85692d0730c4c9
  have hBridge2 : q11EdgeS001G009082P05AtanP3 = N3.frac (932483830287741321724610402686804285463723138890101422032409041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_29047243fd7a2606
  have hBridge3 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge10 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (932483830287741321724610402686804285463723138890101422032409041 : Int) * (976968219693516887281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (911007067569206180039017265596372586734845651298604649940607996415576009816082307521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P05AtanP3 * (q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (911007067569206180039017265596372586734845651298604649940607996415576009816082307521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (911007067569206180039017265596372586734845651298604649940607996415576009816082307521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (911007067569206180039017265596372586734845651298604649940607996415576009816082307521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P05AtanP3 * (q11EdgeS001G009082P05AtanDown ^ 2)) = q11EdgeS001G009082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05AtanDown ^ 2) 3 q11EdgeS001G009082P05AtanP3 q11EdgeS001G009082P05AtanP4 q11EdgeS001G009082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4336564b54d9c2df : q11EdgeS001G009082P05AtanP5 = N3.frac (890024952931298806748099561508705828089377547666161169424181682320726777363892729168509378305059735540401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanP5_exact : (q11EdgeS001G009082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G009082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G009082P05AtanP5 = N3.frac (890024952931298806748099561508705828089377547666161169424181682320726777363892729168509378305059735540401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4336564b54d9c2df
  have hBridge2 : q11EdgeS001G009082P05AtanP4 = N3.frac (911007067569206180039017265596372586734845651298604649940607996415576009816082307521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_be85692d0730c4c9
  have hBridge3 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge10 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (911007067569206180039017265596372586734845651298604649940607996415576009816082307521 : Int) * (976968219693516887281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (890024952931298806748099561508705828089377547666161169424181682320726777363892729168509378305059735540401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P05AtanP4 * (q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (890024952931298806748099561508705828089377547666161169424181682320726777363892729168509378305059735540401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (890024952931298806748099561508705828089377547666161169424181682320726777363892729168509378305059735540401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (890024952931298806748099561508705828089377547666161169424181682320726777363892729168509378305059735540401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P05AtanP4 * (q11EdgeS001G009082P05AtanDown ^ 2)) = q11EdgeS001G009082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05AtanDown ^ 2) 4 q11EdgeS001G009082P05AtanP4 q11EdgeS001G009082P05AtanP5 q11EdgeS001G009082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_50f017666c7f287f : q11EdgeS001G009082P05AtanP6 = N3.frac (869526093748097159544848895338292851623198021641245696577545334062833577920500217469881134381624027888298066960562949938539681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanP6_exact : (q11EdgeS001G009082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G009082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G009082P05AtanP6 = N3.frac (869526093748097159544848895338292851623198021641245696577545334062833577920500217469881134381624027888298066960562949938539681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_50f017666c7f287f
  have hBridge2 : q11EdgeS001G009082P05AtanP5 = N3.frac (890024952931298806748099561508705828089377547666161169424181682320726777363892729168509378305059735540401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4336564b54d9c2df
  have hBridge3 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31256490841 : Int) * (31256490841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (976968219693516887281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G009082P05AtanDown ^ 2) = (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanDown) := pow_two q11EdgeS001G009082P05AtanDown
  have hBridge10 : (q11EdgeS001G009082P05AtanDown ^ 2) = N3.frac (976968219693516887281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (890024952931298806748099561508705828089377547666161169424181682320726777363892729168509378305059735540401 : Int) * (976968219693516887281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (869526093748097159544848895338292851623198021641245696577545334062833577920500217469881134381624027888298066960562949938539681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G009082P05AtanP5 * (q11EdgeS001G009082P05AtanDown ^ 2)) = N3.frac (869526093748097159544848895338292851623198021641245696577545334062833577920500217469881134381624027888298066960562949938539681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (869526093748097159544848895338292851623198021641245696577545334062833577920500217469881134381624027888298066960562949938539681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (869526093748097159544848895338292851623198021641245696577545334062833577920500217469881134381624027888298066960562949938539681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G009082P05AtanP5 * (q11EdgeS001G009082P05AtanDown ^ 2)) = q11EdgeS001G009082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G009082P05AtanDown ^ 2) 5 q11EdgeS001G009082P05AtanP5 q11EdgeS001G009082P05AtanP6 q11EdgeS001G009082P05AtanP5_exact hBridge19
def q11EdgeS001G009082P05AtanSeries : QI := ⟨((1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519 : Rat) / (45045 * 2 ^ 507)), ((1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G009082P05AtanShifted : QI := ⟨((1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519 : Rat) / (45045 * 2 ^ 507)), ((1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G009082P05AtanPositive : QI := ⟨((545018186426860275473776832100963208240814559213970576678659159245208996477827440612630383243679623065718835231563262972999945591547730955222746552340439924138273186819971 : Rat) / (859165191650390625 * 2 ^ 507)), ((545018186427187683571347847492330271522651846797273855152002626935510048554991749822451147722604297392977979062416268894940949803776996913107746279873569217756585973993597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G009082P05AtanValue : QI := ⟨((104041442015 : Rat) / 68719476736), ((832331536121 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_68dc136e346355d7 : q11EdgeS001G009082P05AtanSeries.lo = N3.frac (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e77115cf6fdeb336 : q11EdgeS001G009082P05AtanSeries.hi = N3.frac (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanSeries_exact : atser q11EdgeS001G009082P05AtanRatio = q11EdgeS001G009082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G009082P05AtanRatio q11EdgeS001G009082P05AtanDown q11EdgeS001G009082P05AtanUp q11EdgeS001G009082P05AtanH0 q11EdgeS001G009082P05AtanP6 q11EdgeS001G009082P05AtanSeries
    q11EdgeS001G009082P05AtanDown_exact q11EdgeS001G009082P05AtanUp_exact q11EdgeS001G009082P05AtanH0_exact q11EdgeS001G009082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P05AtanDown = N3.frac (31256490841) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G009082P05AtanUp = N3.frac (62512981683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G009082P05AtanH0 = N3.frac (8728392096453414259688851699985302677553408177358027448534800135341195726156038679956330536385721050215377627974308593717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21ad05ab8d59bfef
  have hBridge7 : q11EdgeS001G009082P05AtanP6 = N3.frac (869526093748097159544848895338292851623198021641245696577545334062833577920500217469881134381624027888298066960562949938539681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_50f017666c7f287f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (31256490841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31256490841 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G009082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31256490841 : Int) * (8728392096453414259688851699985302677553408177358027448534800135341195726156038679956330536385721050215377627974308593717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (272818907619452931391143388670397892975560878983925688522954579300057644624584567136896775690508907249237851906135281942823000645997 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanH0) = N3.frac (272818907619452931391143388670397892975560878983925688522954579300057644624584567136896775690508907249237851906135281942823000645997) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31256490841 : Int) * (869526093748097159544848895338292851623198021641245696577545334062833577920500217469881134381624027888298066960562949938539681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (27178334385247906228491685225870318113336260946558915902906710780397243046779374873485847870157921626396117101030840552957907052091561721 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanP6) = N3.frac (27178334385247906228491685225870318113336260946558915902906710780397243046779374873485847870157921626396117101030840552957907052091561721) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27178334385247906228491685225870318113336260946558915902906710780397243046779374873485847870157921626396117101030840552957907052091561721 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (27178334385247906228491685225870318113336260946558915902906710780397243046779374873485847870157921626396117101030840552957907052091561721 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanP6) / (13 : Rat)) = N3.frac (27178334385247906228491685225870318113336260946558915902906710780397243046779374873485847870157921626396117101030840552957907052091561721) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((272818907619452931391143388670397892975560878983925688522954579300057644624584567136896775690508907249237851906135281942823000645997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (27178334385247906228491685225870318113336260946558915902906710780397243046779374873485847870157921626396117101030840552957907052091561721 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanH0) - ((q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanP6) / (13 : Rat))) = N3.frac (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((272818907619452931391143388670397892975560878983925688522954579300057644624584567136896775690508907249237851906135281942823000645997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (27178334385247906228491685225870318113336260946558915902906710780397243046779374873485847870157921626396117101030840552957907052091561721 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1071907919875698634380143029986731143452479714881162512962757540934734237023028280593153015507838577810727025641683778896776318899295302136555813414424490049 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanH0) + ((q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanP6) / (13 : Rat))) = N3.frac (1071907919875698634380143029986731143452479714881162512962757540934734237023028280593153015507838577810727025641683778896776318899295302136555813414424490049) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62512981683 : Int) * 549755813888 - (31256490841 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G009082P05AtanUp - q11EdgeS001G009082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1071907919875698634380143029986731143452479714881162512962757540934734237023028280593153015507838577810727025641683778896776318899295302136555813414424490049 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanH0) + ((q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P05AtanUp - q11EdgeS001G009082P05AtanDown)) = N3.frac (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G009082P05AtanSeries.lo = N3.frac (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68dc136e346355d7
  have hBridge52 : q11EdgeS001G009082P05AtanSeries.hi = N3.frac (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e77115cf6fdeb336
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanH0) - ((q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanP6) / (13 : Rat))) = q11EdgeS001G009082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanH0) + ((q11EdgeS001G009082P05AtanDown * q11EdgeS001G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G009082P05AtanUp - q11EdgeS001G009082P05AtanDown)) = q11EdgeS001G009082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_db1a16ca87936832 : q11EdgeS001G009082P05AtanShifted.lo = N3.frac (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1b27f2592f52148 : q11EdgeS001G009082P05AtanShifted.hi = N3.frac (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanShifted_exact : atanS q11EdgeS001G009082P05AtanReduced = q11EdgeS001G009082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G009082P05AtanReduced q11EdgeS001G009082P05AtanRatio q11EdgeS001G009082P05AtanIndex q11EdgeS001G009082P05AtanSeries q11EdgeS001G009082P05AtanShifted
    q11EdgeS001G009082P05AtanIndex_exact q11EdgeS001G009082P05AtanRatio_exact q11EdgeS001G009082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P05AtanSeries.lo = N3.frac (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68dc136e346355d7
  have hBridge5 : q11EdgeS001G009082P05AtanSeries.hi = N3.frac (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e77115cf6fdeb336
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G009082P05AtanSeries.lo) = N3.frac (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G009082P05AtanSeries.hi) = N3.frac (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G009082P05AtanShifted.lo = N3.frac (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db1a16ca87936832
  have hBridge17 : q11EdgeS001G009082P05AtanShifted.hi = N3.frac (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1b27f2592f52148
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G009082P05AtanSeries.lo) = q11EdgeS001G009082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G009082P05AtanSeries.hi) = q11EdgeS001G009082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G009082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_83c9a5bb365ef1c8 : q11EdgeS001G009082P05AtanPositive.lo = N3.frac (545018186426860275473776832100963208240814559213970576678659159245208996477827440612630383243679623065718835231563262972999945591547730955222746552340439924138273186819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aaaa9045da75e5d2 : q11EdgeS001G009082P05AtanPositive.hi = N3.frac (545018186427187683571347847492330271522651846797273855152002626935510048554991749822451147722604297392977979062416268894940949803776996913107746279873569217756585973993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G009082P05AtanPositive_exact : atanP q11EdgeS001G009082P05AtanMagnitude = q11EdgeS001G009082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G009082P05AtanMagnitude q11EdgeS001G009082P05AtanReduced q11EdgeS001G009082P05AtanShifted q11EdgeS001G009082P05AtanPositive
    q11EdgeS001G009082P05AtanReduced_exact q11EdgeS001G009082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P05AtanMagnitude = N3.frac (3824802090018117775573) (217459985825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (217459985825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217459985824999999999 rfl
  have hInt7 : (1 : Int) * 217459985825000000000 < (3824802090018117775573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3607342104193117775572 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G009082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G009082P05AtanShifted.lo = N3.frac (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db1a16ca87936832
  have hBridge24 : q11EdgeS001G009082P05AtanShifted.hi = N3.frac (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1b27f2592f52148
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1071907919892864059605849068812730172653655639715445423526276049905736522819698796947539776049625588114986668688667959086273848358319405415910493689280671809 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (545018186426860275473776832100963208240814559213970576678659159245208996477827440612630383243679623065718835231563262972999945591547730955222746552340439924138273186819971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P05AtanShifted.hi) = N3.frac (545018186426860275473776832100963208240814559213970576678659159245208996477827440612630383243679623065718835231563262972999945591547730955222746552340439924138273186819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1071907919875698446034285740218740980005101099599857987542469181281447029879522572440258701326770704553801285447286907971684808755570270138259942419901763519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (545018186427187683571347847492330271522651846797273855152002626935510048554991749822451147722604297392977979062416268894940949803776996913107746279873569217756585973993597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P05AtanShifted.lo) = N3.frac (545018186427187683571347847492330271522651846797273855152002626935510048554991749822451147722604297392977979062416268894940949803776996913107746279873569217756585973993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G009082P05AtanPositive.lo = N3.frac (545018186426860275473776832100963208240814559213970576678659159245208996477827440612630383243679623065718835231563262972999945591547730955222746552340439924138273186819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83c9a5bb365ef1c8
  have hBridge46 : q11EdgeS001G009082P05AtanPositive.hi = N3.frac (545018186427187683571347847492330271522651846797273855152002626935510048554991749822451147722604297392977979062416268894940949803776996913107746279873569217756585973993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aaaa9045da75e5d2
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (545018186426860275473776832100963208240814559213970576678659159245208996477827440612630383243679623065718835231563262972999945591547730955222746552340439924138273186819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (545018186426860275473776832100963208240814559213970576678659159245208996477827440612630383243679623065718835231563262972999945591547730955222746552340439924138273186819971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G009082P05AtanShifted.hi) = q11EdgeS001G009082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (545018186427187683571347847492330271522651846797273855152002626935510048554991749822451147722604297392977979062416268894940949803776996913107746279873569217756585973993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (545018186427187683571347847492330271522651846797273855152002626935510048554991749822451147722604297392977979062416268894940949803776996913107746279873569217756585973993597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G009082P05AtanShifted.lo) = q11EdgeS001G009082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G009082P05AtanValue_exact : atanI q11EdgeS001G009082P05AtanArgument = q11EdgeS001G009082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G009082P05AtanArgument q11EdgeS001G009082P05AtanMagnitude q11EdgeS001G009082P05AtanPositive q11EdgeS001G009082P05AtanValue
    q11EdgeS001G009082P05AtanMagnitude_exact q11EdgeS001G009082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P05AtanArgument = N3.frac (3824802090018117775573) (217459985825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (217459985825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217459985824999999999 rfl
  have hInt7 : (0 : Int) * 217459985825000000000 ≤ (3824802090018117775573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3824802090018117775573 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G009082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G009082P05AtanPositive.lo = N3.frac (545018186426860275473776832100963208240814559213970576678659159245208996477827440612630383243679623065718835231563262972999945591547730955222746552340439924138273186819971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83c9a5bb365ef1c8
  have hBridge10 : q11EdgeS001G009082P05AtanPositive.hi = N3.frac (545018186427187683571347847492330271522651846797273855152002626935510048554991749822451147722604297392977979062416268894940949803776996913107746279873569217756585973993597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aaaa9045da75e5d2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1664663072240 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (545018186426860275473776832100963208240814559213970576678659159245208996477827440612630383243679623065718835231563262972999945591547730955222746552340439924138273186819971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 141809324943664219537891327587187920659803281501332321330123862517269947358471555757337079699621442473295465359093849569711006472746967989404078852762705742201263275114496 rfl
  have hInt13 : (545018186426860275473776832100963208240814559213970576678659159245208996477827440612630383243679623065718835231563262972999945591547730955222746552340439924138273186819971 : Int) * 1099511627776 < ((1664663072240 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218175733485734487822323833285857010520857463039707359925429994113321719777877480679960042636365746879394209168557379430802155932305296488347834050712494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G009082P05AtanPositive.lo) = N3.frac (1664663072240) 1099511627776 := root129_rdn_cert (1664663072240 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1664663072242 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (545018186427187683571347847492330271522651846797273855152002626935510048554991749822451147722604297392977979062416268894940949803776996913107746279873569217756585973993597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141813276821616076896825613639859716169563450263589025373942822734953857722739596747229073019013215161902742647363755397470623127454616144919640542627647210190240871350271 rfl
  have hInt17 : (545018186427187683571347847492330271522651846797273855152002626935510048554991749822451147722604297392977979062416268894940949803776996913107746279873569217756585973993597 : Int) * 1099511627776 ≤ (1664663072242 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 218171781607782630463389547233185215011097294277450655881611033895637809413609439690068049316973974190786931880287473603042539277597648332832272360847552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G009082P05AtanPositive.hi) = N3.frac (1664663072242) 1099511627776 := root129_rup_cert (1664663072242 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G009082P05AtanValue.lo = N3.frac (104041442015) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G009082P05AtanValue.hi = N3.frac (832331536121) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664663072240 : Int) * 68719476736 = (104041442015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G009082P05AtanPositive.lo) = q11EdgeS001G009082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664663072242 : Int) * 549755813888 = (832331536121 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G009082P05AtanPositive.hi) = q11EdgeS001G009082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G009082P05 : EV := ⟨⟨((-820609805187 : Rat) / 1099511627776), ((-6411014103 : Rat) / 8589934592)⟩, ⟨((467718919389 : Rat) / 1099511627776), ((233859459695 : Rat) / 549755813888)⟩, ⟨((104041442015 : Rat) / 68719476736), ((832331536121 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G009082P05AtU_exact : edge q11EdgeS001G009082P05U q11EdgeS001G009082Y = q11EdgeS001G009082P05 := by
  refine q11Edge082_exact q11EdgeS001G009082P05U q11EdgeS001G009082Y q11EdgeS001G009082P05LogArgument q11EdgeS001G009082P05AtanArgument q11EdgeS001G009082P05LogValue q11EdgeS001G009082P05AtanValue q11EdgeS001G009082P05
    q11EdgeS001G009082P05LogArgument_exact q11EdgeS001G009082P05AtanArgument_exact q11EdgeS001G009082P05LogValue_exact q11EdgeS001G009082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G009082P05U = N3.frac (3824802090018117775573) (2503607013248031822500) := rfl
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
  have hInt18 : (0 : Int) * 2503607013248031822500 ≤ (3824802090018117775573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3824802090018117775573 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G009082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001442805299212729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001442805299212728 rfl
  have hInt22 : (0 : Int) * 1001442805299212729 ≤ (86983994330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86983994330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G009082P05LogValue.lo = N3.frac (467718919389) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G009082P05LogValue.hi = N3.frac (233859459695) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (467718919389 : Int) * (1099511627776 : Int) = (467718919389 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.lo) = N3.frac (467718919389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (233859459695 : Int) * (549755813888 : Int) = (233859459695 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.hi) = N3.frac (233859459695) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G009082P05AtanValue.lo = N3.frac (104041442015) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G009082P05AtanValue.hi = N3.frac (832331536121) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((467718919389 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631792708387 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631792708387) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3824802090018117775573 : Int) * (-631792708387 : Int) * (2752745022447753065985222901760000 : Int) = (-2416482071496804807329213500830751 : Int) * 2503607013248031822500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2416482071496804807329213500830751) (2752745022447753065985222901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537645512196826770700238848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86983994330000000 : Int) * (104041442015 : Int) * (537645512196826770700238848 : Int) = (70702657830607685741796875 : Int) * 1001442805299212729 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G009082Y * q11EdgeS001G009082P05AtanValue.lo) = N3.frac (70702657830607685741796875) (537645512196826770700238848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537645512196826770700238848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752745022447753065985222901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2416482071496804807329213500830751 : Int) * 537645512196826770700238848 + (70702657830607685741796875 : Int) * 2752745022447753065985222901760000) * (2752745022447753065985222901760000 : Int) = (-2054484463404093456331213500830751 : Int) * 2752745022447753065985222901760000 * 537645512196826770700238848 := rfl
  have hBridge57 : ((q11EdgeS001G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P05AtanValue.lo)) = N3.frac (-2054484463404093456331213500830751) (2752745022447753065985222901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((233859459695 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315896354193 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.hi) - (1 : Rat)) = N3.frac (-315896354193) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2503607013248031822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3824802090018117775573 : Int) * (-315896354193 : Int) * (1376372511223876532992611450880000 : Int) = (-1208241035746490002619597691527589 : Int) * 2503607013248031822500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1208241035746490002619597691527589) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001442805299212729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (86983994330000000 : Int) * (832331536121 : Int) * (4301164097574614165601910784 : Int) = (565621262645541048390078125 : Int) * 1001442805299212729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G009082Y * q11EdgeS001G009082P05AtanValue.hi) = N3.frac (565621262645541048390078125) (4301164097574614165601910784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301164097574614165601910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376372511223876532992611450880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1208241035746490002619597691527589 : Int) * 4301164097574614165601910784 + (565621262645541048390078125 : Int) * 1376372511223876532992611450880000) * (1376372511223876532992611450880000 : Int) = (-1027242231699916867134772691527589 : Int) * 1376372511223876532992611450880000 * 4301164097574614165601910784 := rfl
  have hBridge77 : ((q11EdgeS001G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P05AtanValue.hi)) = N3.frac (-1027242231699916867134772691527589) (1376372511223876532992611450880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752745022447753065985222901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-820609805187 : Int) * 2752745022447753065985222901760000 ≤ (-2054484463404093456331213500830751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2397887131653192338237879142580224 rfl
  have hInt80 : (-2054484463404093456331213500830751 : Int) * 1099511627776 < ((-820609805187 : Int)+1) * 2752745022447753065985222901760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354857890794560727747343759179775 rfl
  have hBridge81 : (rdn ((q11EdgeS001G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P05AtanValue.lo))) = N3.frac (-820609805187) 1099511627776 := root129_rdn_cert (-820609805187 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376372511223876532992611450880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-820609805184 : Int)-1) * 1376372511223876532992611450880000 < (-1027242231699916867134772691527589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788005512327868517784891410087935 rfl
  have hInt84 : (-1027242231699916867134772691527589 : Int) * 1099511627776 ≤ (-820609805184 : Int) * 1376372511223876532992611450880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 588366998896008015207720040792064 rfl
  have hBridge85 : (rup ((q11EdgeS001G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P05AtanValue.hi))) = N3.frac (-820609805184) 1099511627776 := root129_rup_cert (-820609805184 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G009082P05.g.lo = N3.frac (-820609805187) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-820609805187 : Int) * 1099511627776 = (-820609805187 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P05AtanValue.lo))) = q11EdgeS001G009082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G009082P05.g.hi = N3.frac (-6411014103) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-820609805184 : Int) * 8589934592 = (-6411014103 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G009082Y * q11EdgeS001G009082P05AtanValue.hi))) = q11EdgeS001G009082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G009082P05.l.lo = N3.frac (467718919389) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (467718919389 : Int) * 1099511627776 = (467718919389 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.lo) = q11EdgeS001G009082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G009082P05.l.hi = N3.frac (233859459695) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (233859459695 : Int) * 549755813888 = (233859459695 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G009082P05LogValue.hi) = q11EdgeS001G009082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G009082P05.a.lo = N3.frac (104041442015) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104041442015 : Int) * 68719476736 = (104041442015 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G009082P05AtanValue.lo = q11EdgeS001G009082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G009082P05.a.hi = N3.frac (832331536121) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (832331536121 : Int) * 549755813888 = (832331536121 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G009082P05AtanValue.hi = q11EdgeS001G009082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G009082P05_exact : edge (q11EdgeS001G009082X - pinnedEdge 5) q11EdgeS001G009082Y = q11EdgeS001G009082P05 := by
  rw [q11EdgeS001G009082P05U_exact]
  exact q11EdgeS001G009082P05AtU_exact

end Li2Lean.P0.Q11Data
end
