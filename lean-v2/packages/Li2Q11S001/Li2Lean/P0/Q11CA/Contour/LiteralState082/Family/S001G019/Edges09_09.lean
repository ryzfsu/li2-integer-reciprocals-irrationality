/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G019.Coordinates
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
def q11EdgeS001G019082F00U : Rat := ((908477974823638877469 : Rat) / 313151729055571405000)
def q11EdgeS001G019082F00LogArgument : Rat := ((826400272096010860649879986090394395845961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082F00AtanArgument : Rat := ((129782567831948411067 : Rat) / 4668700287500000000)
theorem q11EdgeS001G019082F00U_exact : q11EdgeS001G019082X + frequencyEdge 0 = q11EdgeS001G019082F00U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 2 + (1 : Int) * 313151729055571405000) * (313151729055571405000 : Int) = (908477974823638877469 : Int) * 313151729055571405000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G019082X + frequencyEdge 0) = N3.frac (908477974823638877469) (313151729055571405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082F00U = N3.frac (908477974823638877469) (313151729055571405000) := rfl
  have hInt9 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908477974823638877469 : Int) * 313151729055571405000 = (908477974823638877469 : Int) * 313151729055571405000 := rfl
  have hBridge12 : (q11EdgeS001G019082X + frequencyEdge 0) = q11EdgeS001G019082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082F00LogArgument_exact : q11EdgeS001G019082F00U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082F00LogArgument := by
  have hBridge1 : q11EdgeS001G019082F00U = N3.frac (908477974823638877469) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908477974823638877469 : Int) * (908477974823638877469 : Int) * (98064005410494004120506671053674025000000 : Int) = (825332230739660234099723736090394395845961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082F00U * q11EdgeS001G019082F00U) = N3.frac (825332230739660234099723736090394395845961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00U ^ 2) = (q11EdgeS001G019082F00U * q11EdgeS001G019082F00U) := pow_two q11EdgeS001G019082F00U
  have hBridge8 : (q11EdgeS001G019082F00U ^ 2) = N3.frac (825332230739660234099723736090394395845961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt10 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6536180402500000 : Int) * (6536180402500000 : Int) * (3922560216419760164820266842146961 : Int) = (42721654254025062006250000000000 : Int) * 62630345811114281 * 62630345811114281 := rfl
  have hBridge14 : (q11EdgeS001G019082Y * q11EdgeS001G019082Y) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G019082Y ^ 2) = (q11EdgeS001G019082Y * q11EdgeS001G019082Y) := pow_two q11EdgeS001G019082Y
  have hBridge16 : (q11EdgeS001G019082Y ^ 2) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := hBridge15.trans hBridge14
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((825332230739660234099723736090394395845961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (826400272096010860649879986090394395845961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082F00U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (826400272096010860649879986090394395845961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082F00LogArgument = N3.frac (826400272096010860649879986090394395845961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (826400272096010860649879986090394395845961 : Int) * 98064005410494004120506671053674025000000 = (826400272096010860649879986090394395845961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082F00U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082F00AtanArgument_exact : q11EdgeS001G019082F00U / q11EdgeS001G019082Y = q11EdgeS001G019082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G019082F00U = N3.frac (908477974823638877469) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908477974823638877469 : Int) * 62630345811114281 * (4668700287500000000 : Int) = (129782567831948411067 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082F00U / q11EdgeS001G019082Y) = N3.frac (129782567831948411067) (4668700287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082F00AtanArgument = N3.frac (129782567831948411067) (4668700287500000000) := rfl
  have hInt10 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (129782567831948411067 : Int) * 4668700287500000000 = (129782567831948411067 : Int) * 4668700287500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082F00U / q11EdgeS001G019082Y) = q11EdgeS001G019082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082F00LogK : Int := 3
def q11EdgeS001G019082F00LogDown : Rat := ((289554735375 : Rat) / 274877906944)
def q11EdgeS001G019082F00LogUp : Rat := ((1158218941501 : Rat) / 1099511627776)
def q11EdgeS001G019082F00LogY : Rat := ((14676828431 : Rat) / 564432642319)
theorem q11EdgeS001G019082F00LogK_exact : logRed q11EdgeS001G019082F00LogArgument = q11EdgeS001G019082F00LogK := by
  have hBridge1 : q11EdgeS001G019082F00LogArgument = N3.frac (826400272096010860649879986090394395845961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-25736724075912947663833507487904298300359 : Int) * 826400272096010860649879986090394395845961 + (216887283873052951760232166532797211731531 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082F00LogArgument.num = (826400272096010860649879986090394395845961 : Int) ∧ q11EdgeS001G019082F00LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (-25736724075912947663833507487904298300359) (216887283873052951760232166532797211731531) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 826400272096010860649879986090394395845961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (826400272096010860649879986090394395845961 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 826400272096010860649879986090394395845961 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98064005410494004120506671053674025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98064005410494004120506671053674025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98064005410494004120506671053674025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (784512043283952032964053368429392200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (826400272096010860649879986090394395845961 : Int) * 1 * (784512043283952032964053368429392200000000 : Int) = (826400272096010860649879986090394395845961 : Int) * 98064005410494004120506671053674025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082F00LogArgument / pow2z (3 : Int)) = N3.frac (826400272096010860649879986090394395845961) (784512043283952032964053368429392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (784512043283952032964053368429392200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784512043283952032964053368429392199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (826400272096010860649879986090394395845961 : Int) * 3 ≤ (4 : Int) * 784512043283952032964053368429392200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658847356847775549906573515446385612462117 rfl
  have hBridge42 : (q11EdgeS001G019082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (784512043283952032964053368429392200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784512043283952032964053368429392199999999 rfl
  have hInt45 : (2 : Int) * 784512043283952032964053368429392200000000 ≤ (826400272096010860649879986090394395845961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 910176729720128516021533221412398787537883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G019082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G019082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 826400272096010860649879986090394395845961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G019082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G019082F00LogDown_exact : rdn (q11EdgeS001G019082F00LogArgument / pow2z q11EdgeS001G019082F00LogK) = q11EdgeS001G019082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G019082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F00LogArgument = N3.frac (826400272096010860649879986090394395845961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784512043283952032964053368429392200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826400272096010860649879986090394395845961 : Int) * 1 * (784512043283952032964053368429392200000000 : Int) = (826400272096010860649879986090394395845961 : Int) * 98064005410494004120506671053674025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F00LogArgument / pow2z q11EdgeS001G019082F00LogK) = N3.frac (826400272096010860649879986090394395845961) (784512043283952032964053368429392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784512043283952032964053368429392200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158218941500 : Int) * 784512043283952032964053368429392200000000 ≤ (826400272096010860649879986090394395845961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 473105192925248793493629082064371665012736 rfl
  have hInt18 : (826400272096010860649879986090394395845961 : Int) * 1099511627776 < ((1158218941500 : Int)+1) * 784512043283952032964053368429392200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311406850358703239470424286365020534987263 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082F00LogArgument / pow2z q11EdgeS001G019082F00LogK)) = N3.frac (1158218941500) 1099511627776 := root129_rdn_cert (1158218941500 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082F00LogDown = N3.frac (289554735375) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158218941500 : Int) * 274877906944 = (289554735375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082F00LogArgument / pow2z q11EdgeS001G019082F00LogK)) = q11EdgeS001G019082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082F00LogUp_exact : rup (q11EdgeS001G019082F00LogArgument / pow2z q11EdgeS001G019082F00LogK) = q11EdgeS001G019082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G019082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F00LogArgument = N3.frac (826400272096010860649879986090394395845961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784512043283952032964053368429392200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (826400272096010860649879986090394395845961 : Int) * 1 * (784512043283952032964053368429392200000000 : Int) = (826400272096010860649879986090394395845961 : Int) * 98064005410494004120506671053674025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F00LogArgument / pow2z q11EdgeS001G019082F00LogK) = N3.frac (826400272096010860649879986090394395845961) (784512043283952032964053368429392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784512043283952032964053368429392200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158218941501 : Int)-1) * 784512043283952032964053368429392200000000 < (826400272096010860649879986090394395845961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473105192925248793493629082064371665012735 rfl
  have hInt18 : (826400272096010860649879986090394395845961 : Int) * 1099511627776 ≤ (1158218941501 : Int) * 784512043283952032964053368429392200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311406850358703239470424286365020534987264 rfl
  have hBridge19 : (rup (q11EdgeS001G019082F00LogArgument / pow2z q11EdgeS001G019082F00LogK)) = N3.frac (1158218941501) 1099511627776 := root129_rup_cert (1158218941501 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082F00LogUp = N3.frac (1158218941501) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158218941501 : Int) * 1099511627776 = (1158218941501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082F00LogArgument / pow2z q11EdgeS001G019082F00LogK)) = q11EdgeS001G019082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082F00LogY_exact : logCoordinate q11EdgeS001G019082F00LogDown = q11EdgeS001G019082F00LogY := by
  have hBridge1 : q11EdgeS001G019082F00LogDown = N3.frac (289554735375) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((289554735375 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (14676828431 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082F00LogDown - (1 : Rat)) = N3.frac (14676828431) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((289554735375 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (564432642319 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082F00LogDown + (1 : Rat)) = N3.frac (564432642319) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14676828431 : Int) * 274877906944 * (564432642319 : Int) = (14676828431 : Int) * 274877906944 * (564432642319 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082F00LogDown - (1 : Rat)) / (q11EdgeS001G019082F00LogDown + (1 : Rat))) = N3.frac (14676828431) (564432642319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082F00LogDown = ((q11EdgeS001G019082F00LogDown - (1 : Rat)) / (q11EdgeS001G019082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082F00LogDown = N3.frac (14676828431) (564432642319) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt23 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14676828431 : Int) * 564432642319 = (14676828431 : Int) * 564432642319 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082F00LogDown = q11EdgeS001G019082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082F00LogH0 : Rat := ((1624891359838195261047477572117165625545776778777982166672781253077784607382292413412520095410578291612803126959818449844 : Rat) / 1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495)
def q11EdgeS001G019082F00LogH1 : Rat := ((1700423730058224728217849317768914503109845835501464975162297482150300441508676952806623530477509 : Rat) / 5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295)
def q11EdgeS001G019082F00LogH2 : Rat := ((3202710867270363441972500271309607556205572338381201726717327774718732704 : Rat) / 16005820080335504487204649122264102121602505064184893248446370318677430095)
def q11EdgeS001G019082F00LogH3 : Rat := ((1436197281190591410159676678466509762756575275417 : Rat) / 10048093843147164824684570762848445897836312898979)
def q11EdgeS001G019082F00LogH4 : Rat := ((3506364968502427175971220 : Rat) / 31539836563805610780078339)
def q11EdgeS001G019082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082F00LogP1 : Rat := ((215409292793009921761 : Rat) / 318584207715208189697761)
def q11EdgeS001G019082F00LogP2 : Rat := ((46401163421584676219889542435387341341121 : Rat) / 101495897405526917421056270331802483816528413121)
def q11EdgeS001G019082F00LogP3 : Rat := ((9995241797416435597145881801981866222801810050984165022034081 : Rat) / 32334990061283847448898281055078994185055565786232107572618929936722081)
def q11EdgeS001G019082F00LogP4 : Rat := ((2153067966876607736896276224508749042585445587485814873347661913253811414885536641 : Rat) / 10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641)
def q11EdgeS001G019082F00LogP5 : Rat := ((463790848080173783925483179935065960838936232425511304400338256000128431163696267931296294449908744801 : Rat) / 3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801)
def q11EdgeS001G019082F00LogP6 : Rat := ((99904858588820538181875761993751900572043122525185944417096179048435712678639585181197291045443339967223443140230725514561 : Rat) / 1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561)
theorem q11EdgeS001G019082F00LogH6_exact : hsum (q11EdgeS001G019082F00LogY ^ 2) 6 0 = q11EdgeS001G019082F00LogH6 := by
  have hBridge1 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt2 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge6 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge8 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082F00LogH5_exact : hsum (q11EdgeS001G019082F00LogY ^ 2) 5 1 = q11EdgeS001G019082F00LogH5 := by
  have hBridge1 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt2 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge6 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge8 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (215409292793009921761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 318584207715208189697761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH6)) = q11EdgeS001G019082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 5 0 q11EdgeS001G019082F00LogH6 q11EdgeS001G019082F00LogH5 q11EdgeS001G019082F00LogH6_exact hBridge32
theorem q11EdgeS001G019082F00LogH4_exact : hsum (q11EdgeS001G019082F00LogY ^ 2) 4 2 = q11EdgeS001G019082F00LogH4 := by
  have hBridge1 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt2 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge6 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge8 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F00LogH4 = N3.frac (3506364968502427175971220) (31539836563805610780078339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3504426284867290086675371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (215409292793009921761 : Int) * (1 : Int) * (3504426284867290086675371 : Int) = (215409292793009921761 : Int) * 318584207715208189697761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH5) = N3.frac (215409292793009921761) (3504426284867290086675371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3504426284867290086675371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31539836563805610780078339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3504426284867290086675371 + (215409292793009921761 : Int) * 9) * (31539836563805610780078339 : Int) = (3506364968502427175971220 : Int) * 9 * 3504426284867290086675371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH5)) = N3.frac (3506364968502427175971220) (31539836563805610780078339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31539836563805610780078339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31539836563805610780078339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3506364968502427175971220 : Int) * 31539836563805610780078339 = (3506364968502427175971220 : Int) * 31539836563805610780078339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH5)) = q11EdgeS001G019082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 4 1 q11EdgeS001G019082F00LogH5 q11EdgeS001G019082F00LogH4 q11EdgeS001G019082F00LogH5_exact hBridge32
theorem q11EdgeS001G019082F00LogH3_exact : hsum (q11EdgeS001G019082F00LogY ^ 2) 3 3 = q11EdgeS001G019082F00LogH3 := by
  have hBridge1 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt2 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge6 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge8 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F00LogH3 = N3.frac (1436197281190591410159676678466509762756575275417) (10048093843147164824684570762848445897836312898979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F00LogH4 = N3.frac (3506364968502427175971220) (31539836563805610780078339) := rfl
  have hInt19 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31539836563805610780078339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10048093843147164824684570762848445897836312898979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (215409292793009921761 : Int) * (3506364968502427175971220 : Int) * (10048093843147164824684570762848445897836312898979 : Int) = (755303598139292347595140916731777351387718420 : Int) * 318584207715208189697761 * 31539836563805610780078339 := rfl
  have hBridge23 : ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH4) = N3.frac (755303598139292347595140916731777351387718420) (10048093843147164824684570762848445897836312898979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10048093843147164824684570762848445897836312898979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10048093843147164824684570762848445897836312898979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10048093843147164824684570762848445897836312898979 + (755303598139292347595140916731777351387718420 : Int) * 7) * (10048093843147164824684570762848445897836312898979 : Int) = (1436197281190591410159676678466509762756575275417 : Int) * 7 * 10048093843147164824684570762848445897836312898979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH4)) = N3.frac (1436197281190591410159676678466509762756575275417) (10048093843147164824684570762848445897836312898979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10048093843147164824684570762848445897836312898979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10048093843147164824684570762848445897836312898979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1436197281190591410159676678466509762756575275417 : Int) * 10048093843147164824684570762848445897836312898979 = (1436197281190591410159676678466509762756575275417 : Int) * 10048093843147164824684570762848445897836312898979 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH4)) = q11EdgeS001G019082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 3 2 q11EdgeS001G019082F00LogH4 q11EdgeS001G019082F00LogH3 q11EdgeS001G019082F00LogH4_exact hBridge32
theorem q11EdgeS001G019082F00LogH2_exact : hsum (q11EdgeS001G019082F00LogY ^ 2) 2 4 = q11EdgeS001G019082F00LogH2 := by
  have hBridge1 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt2 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge6 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge8 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F00LogH2 = N3.frac (3202710867270363441972500271309607556205572338381201726717327774718732704) (16005820080335504487204649122264102121602505064184893248446370318677430095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F00LogH3 = N3.frac (1436197281190591410159676678466509762756575275417) (10048093843147164824684570762848445897836312898979) := rfl
  have hInt19 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10048093843147164824684570762848445897836312898979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3201164016067100897440929824452820424320501012836978649689274063735486019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (215409292793009921761 : Int) * (1436197281190591410159676678466509762756575275417 : Int) * (3201164016067100897440929824452820424320501012836978649689274063735486019 : Int) = (309370240652508906314089371357426377014265108844615405610742196649337 : Int) * 318584207715208189697761 * 10048093843147164824684570762848445897836312898979 := rfl
  have hBridge23 : ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH3) = N3.frac (309370240652508906314089371357426377014265108844615405610742196649337) (3201164016067100897440929824452820424320501012836978649689274063735486019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3201164016067100897440929824452820424320501012836978649689274063735486019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16005820080335504487204649122264102121602505064184893248446370318677430095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3201164016067100897440929824452820424320501012836978649689274063735486019 + (309370240652508906314089371357426377014265108844615405610742196649337 : Int) * 5) * (16005820080335504487204649122264102121602505064184893248446370318677430095 : Int) = (3202710867270363441972500271309607556205572338381201726717327774718732704 : Int) * 5 * 3201164016067100897440929824452820424320501012836978649689274063735486019 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH3)) = N3.frac (3202710867270363441972500271309607556205572338381201726717327774718732704) (16005820080335504487204649122264102121602505064184893248446370318677430095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16005820080335504487204649122264102121602505064184893248446370318677430095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16005820080335504487204649122264102121602505064184893248446370318677430095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3202710867270363441972500271309607556205572338381201726717327774718732704 : Int) * 16005820080335504487204649122264102121602505064184893248446370318677430095 = (3202710867270363441972500271309607556205572338381201726717327774718732704 : Int) * 16005820080335504487204649122264102121602505064184893248446370318677430095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH3)) = q11EdgeS001G019082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 2 3 q11EdgeS001G019082F00LogH3 q11EdgeS001G019082F00LogH2 q11EdgeS001G019082F00LogH3_exact hBridge32
theorem q11EdgeS001G019082F00LogH1_exact : hsum (q11EdgeS001G019082F00LogY ^ 2) 1 5 = q11EdgeS001G019082F00LogH1 := by
  have hBridge1 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt2 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge6 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge8 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F00LogH1 = N3.frac (1700423730058224728217849317768914503109845835501464975162297482150300441508676952806623530477509) (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F00LogH2 = N3.frac (3202710867270363441972500271309607556205572338381201726717327774718732704) (16005820080335504487204649122264102121602505064184893248446370318677430095) := rfl
  have hInt19 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16005820080335504487204649122264102121602505064184893248446370318677430095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (215409292793009921761 : Int) * (3202710867270363441972500271309607556205572338381201726717327774718732704 : Int) * (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 : Int) = (689893682939196455895154735665257580144875705019674420153259658781363912898580023380111971744 : Int) * 318584207715208189697761 * 16005820080335504487204649122264102121602505064184893248446370318677430095 := rfl
  have hBridge23 : ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH2) = N3.frac (689893682939196455895154735665257580144875705019674420153259658781363912898580023380111971744) (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 + (689893682939196455895154735665257580144875705019674420153259658781363912898580023380111971744 : Int) * 3) * (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 : Int) = (1700423730058224728217849317768914503109845835501464975162297482150300441508676952806623530477509 : Int) * 3 * 5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH2)) = N3.frac (1700423730058224728217849317768914503109845835501464975162297482150300441508676952806623530477509) (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1700423730058224728217849317768914503109845835501464975162297482150300441508676952806623530477509 : Int) * 5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 = (1700423730058224728217849317768914503109845835501464975162297482150300441508676952806623530477509 : Int) * 5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH2)) = q11EdgeS001G019082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 1 4 q11EdgeS001G019082F00LogH2 q11EdgeS001G019082F00LogH1 q11EdgeS001G019082F00LogH2_exact hBridge32
theorem q11EdgeS001G019082F00LogH0_exact : hsum (q11EdgeS001G019082F00LogY ^ 2) 0 6 = q11EdgeS001G019082F00LogH0 := by
  have hBridge1 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt2 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge6 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge8 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F00LogH0 = N3.frac (1624891359838195261047477572117165625545776778777982166672781253077784607382292413412520095410578291612803126959818449844) (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F00LogH1 = N3.frac (1700423730058224728217849317768914503109845835501464975162297482150300441508676952806623530477509) (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295) := rfl
  have hInt19 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (215409292793009921761 : Int) * (1700423730058224728217849317768914503109845835501464975162297482150300441508676952806623530477509 : Int) * (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 : Int) = (366287073140294196616319919001877069171037806843556072462296501877714190289688561424231854758505050880179011060173349 : Int) * 318584207715208189697761 * 5099201509125856595285862489099747736589102879389335902226432667474557232787335118349730255517295 := rfl
  have hBridge23 : ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH1) = N3.frac (366287073140294196616319919001877069171037806843556072462296501877714190289688561424231854758505050880179011060173349) (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 + (366287073140294196616319919001877069171037806843556072462296501877714190289688561424231854758505050880179011060173349 : Int) * 1) * (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 : Int) = (1624891359838195261047477572117165625545776778777982166672781253077784607382292413412520095410578291612803126959818449844 : Int) * 1 * 1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH1)) = N3.frac (1624891359838195261047477572117165625545776778777982166672781253077784607382292413412520095410578291612803126959818449844) (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1624891359838195261047477572117165625545776778777982166672781253077784607382292413412520095410578291612803126959818449844 : Int) * 1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 = (1624891359838195261047477572117165625545776778777982166672781253077784607382292413412520095410578291612803126959818449844 : Int) * 1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082F00LogY ^ 2) * q11EdgeS001G019082F00LogH1)) = q11EdgeS001G019082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 0 5 q11EdgeS001G019082F00LogH1 q11EdgeS001G019082F00LogH0 q11EdgeS001G019082F00LogH1_exact hBridge32
theorem q11EdgeS001G019082F00LogP0_exact : (q11EdgeS001G019082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082F00LogP0 := by
  have hBridge1 : q11EdgeS001G019082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082F00LogP1_exact : (q11EdgeS001G019082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082F00LogP1 := by
  have hBridge1 : q11EdgeS001G019082F00LogP1 = N3.frac (215409292793009921761) (318584207715208189697761) := rfl
  have hBridge2 : q11EdgeS001G019082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt4 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge8 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge10 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (215409292793009921761 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 1 * 318584207715208189697761 := rfl
  have hBridge15 : (q11EdgeS001G019082F00LogP0 * (q11EdgeS001G019082F00LogY ^ 2)) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215409292793009921761 : Int) * 318584207715208189697761 = (215409292793009921761 : Int) * 318584207715208189697761 := rfl
  have hBridge19 : (q11EdgeS001G019082F00LogP0 * (q11EdgeS001G019082F00LogY ^ 2)) = q11EdgeS001G019082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 0 q11EdgeS001G019082F00LogP0 q11EdgeS001G019082F00LogP1 q11EdgeS001G019082F00LogP0_exact hBridge19
theorem q11EdgeS001G019082F00LogP2_exact : (q11EdgeS001G019082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082F00LogP2 := by
  have hBridge1 : q11EdgeS001G019082F00LogP2 = N3.frac (46401163421584676219889542435387341341121) (101495897405526917421056270331802483816528413121) := rfl
  have hBridge2 : q11EdgeS001G019082F00LogP1 = N3.frac (215409292793009921761) (318584207715208189697761) := rfl
  have hBridge3 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt4 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge8 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge10 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge9.trans hBridge8
  have hInt11 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101495897405526917421056270331802483816528413121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215409292793009921761 : Int) * (215409292793009921761 : Int) * (101495897405526917421056270331802483816528413121 : Int) = (46401163421584676219889542435387341341121 : Int) * 318584207715208189697761 * 318584207715208189697761 := rfl
  have hBridge15 : (q11EdgeS001G019082F00LogP1 * (q11EdgeS001G019082F00LogY ^ 2)) = N3.frac (46401163421584676219889542435387341341121) (101495897405526917421056270331802483816528413121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101495897405526917421056270331802483816528413121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101495897405526917421056270331802483816528413121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46401163421584676219889542435387341341121 : Int) * 101495897405526917421056270331802483816528413121 = (46401163421584676219889542435387341341121 : Int) * 101495897405526917421056270331802483816528413121 := rfl
  have hBridge19 : (q11EdgeS001G019082F00LogP1 * (q11EdgeS001G019082F00LogY ^ 2)) = q11EdgeS001G019082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 1 q11EdgeS001G019082F00LogP1 q11EdgeS001G019082F00LogP2 q11EdgeS001G019082F00LogP1_exact hBridge19
theorem q11EdgeS001G019082F00LogP3_exact : (q11EdgeS001G019082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082F00LogP3 := by
  have hBridge1 : q11EdgeS001G019082F00LogP3 = N3.frac (9995241797416435597145881801981866222801810050984165022034081) (32334990061283847448898281055078994185055565786232107572618929936722081) := rfl
  have hBridge2 : q11EdgeS001G019082F00LogP2 = N3.frac (46401163421584676219889542435387341341121) (101495897405526917421056270331802483816528413121) := rfl
  have hBridge3 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt4 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge8 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge10 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge9.trans hBridge8
  have hInt11 : (101495897405526917421056270331802483816528413121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32334990061283847448898281055078994185055565786232107572618929936722081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46401163421584676219889542435387341341121 : Int) * (215409292793009921761 : Int) * (32334990061283847448898281055078994185055565786232107572618929936722081 : Int) = (9995241797416435597145881801981866222801810050984165022034081 : Int) * 101495897405526917421056270331802483816528413121 * 318584207715208189697761 := rfl
  have hBridge15 : (q11EdgeS001G019082F00LogP2 * (q11EdgeS001G019082F00LogY ^ 2)) = N3.frac (9995241797416435597145881801981866222801810050984165022034081) (32334990061283847448898281055078994185055565786232107572618929936722081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32334990061283847448898281055078994185055565786232107572618929936722081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32334990061283847448898281055078994185055565786232107572618929936722081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9995241797416435597145881801981866222801810050984165022034081 : Int) * 32334990061283847448898281055078994185055565786232107572618929936722081 = (9995241797416435597145881801981866222801810050984165022034081 : Int) * 32334990061283847448898281055078994185055565786232107572618929936722081 := rfl
  have hBridge19 : (q11EdgeS001G019082F00LogP2 * (q11EdgeS001G019082F00LogY ^ 2)) = q11EdgeS001G019082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 2 q11EdgeS001G019082F00LogP2 q11EdgeS001G019082F00LogP3 q11EdgeS001G019082F00LogP2_exact hBridge19
theorem q11EdgeS001G019082F00LogP4_exact : (q11EdgeS001G019082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082F00LogP4 := by
  have hBridge1 : q11EdgeS001G019082F00LogP4 = N3.frac (2153067966876607736896276224508749042585445587485814873347661913253811414885536641) (10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641) := rfl
  have hBridge2 : q11EdgeS001G019082F00LogP3 = N3.frac (9995241797416435597145881801981866222801810050984165022034081) (32334990061283847448898281055078994185055565786232107572618929936722081) := rfl
  have hBridge3 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt4 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge8 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge10 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge9.trans hBridge8
  have hInt11 : (32334990061283847448898281055078994185055565786232107572618929936722081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9995241797416435597145881801981866222801810050984165022034081 : Int) * (215409292793009921761 : Int) * (10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641 : Int) = (2153067966876607736896276224508749042585445587485814873347661913253811414885536641 : Int) * 32334990061283847448898281055078994185055565786232107572618929936722081 * 318584207715208189697761 := rfl
  have hBridge15 : (q11EdgeS001G019082F00LogP3 * (q11EdgeS001G019082F00LogY ^ 2)) = N3.frac (2153067966876607736896276224508749042585445587485814873347661913253811414885536641) (10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2153067966876607736896276224508749042585445587485814873347661913253811414885536641 : Int) * 10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641 = (2153067966876607736896276224508749042585445587485814873347661913253811414885536641 : Int) * 10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641 := rfl
  have hBridge19 : (q11EdgeS001G019082F00LogP3 * (q11EdgeS001G019082F00LogY ^ 2)) = q11EdgeS001G019082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 3 q11EdgeS001G019082F00LogP3 q11EdgeS001G019082F00LogP4 q11EdgeS001G019082F00LogP3_exact hBridge19
theorem q11EdgeS001G019082F00LogP5_exact : (q11EdgeS001G019082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082F00LogP5 := by
  have hBridge1 : q11EdgeS001G019082F00LogP5 = N3.frac (463790848080173783925483179935065960838936232425511304400338256000128431163696267931296294449908744801) (3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801) := rfl
  have hBridge2 : q11EdgeS001G019082F00LogP4 = N3.frac (2153067966876607736896276224508749042585445587485814873347661913253811414885536641) (10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641) := rfl
  have hBridge3 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt4 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge8 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge10 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge9.trans hBridge8
  have hInt11 : (10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2153067966876607736896276224508749042585445587485814873347661913253811414885536641 : Int) * (215409292793009921761 : Int) * (3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801 : Int) = (463790848080173783925483179935065960838936232425511304400338256000128431163696267931296294449908744801 : Int) * 10301417190153245647042146442625753003210308847251183640861480136312236833913808319898444960641 * 318584207715208189697761 := rfl
  have hBridge15 : (q11EdgeS001G019082F00LogP4 * (q11EdgeS001G019082F00LogY ^ 2)) = N3.frac (463790848080173783925483179935065960838936232425511304400338256000128431163696267931296294449908744801) (3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (463790848080173783925483179935065960838936232425511304400338256000128431163696267931296294449908744801 : Int) * 3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801 = (463790848080173783925483179935065960838936232425511304400338256000128431163696267931296294449908744801 : Int) * 3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801 := rfl
  have hBridge19 : (q11EdgeS001G019082F00LogP4 * (q11EdgeS001G019082F00LogY ^ 2)) = q11EdgeS001G019082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 4 q11EdgeS001G019082F00LogP4 q11EdgeS001G019082F00LogP5 q11EdgeS001G019082F00LogP4_exact hBridge19
theorem q11EdgeS001G019082F00LogP6_exact : (q11EdgeS001G019082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082F00LogP6 := by
  have hBridge1 : q11EdgeS001G019082F00LogP6 = N3.frac (99904858588820538181875761993751900572043122525185944417096179048435712678639585181197291045443339967223443140230725514561) (1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561) := rfl
  have hBridge2 : q11EdgeS001G019082F00LogP5 = N3.frac (463790848080173783925483179935065960838936232425511304400338256000128431163696267931296294449908744801) (3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801) := rfl
  have hBridge3 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hInt4 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge8 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge10 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge9.trans hBridge8
  have hInt11 : (3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (463790848080173783925483179935065960838936232425511304400338256000128431163696267931296294449908744801 : Int) * (215409292793009921761 : Int) * (1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561 : Int) = (99904858588820538181875761993751900572043122525185944417096179048435712678639585181197291045443339967223443140230725514561 : Int) * 3281868833868797912830022731713462118134557052466946688081452437527084632711116615860799724355191488003884743330824801 * 318584207715208189697761 := rfl
  have hBridge15 : (q11EdgeS001G019082F00LogP5 * (q11EdgeS001G019082F00LogY ^ 2)) = N3.frac (99904858588820538181875761993751900572043122525185944417096179048435712678639585181197291045443339967223443140230725514561) (1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99904858588820538181875761993751900572043122525185944417096179048435712678639585181197291045443339967223443140230725514561 : Int) * 1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561 = (99904858588820538181875761993751900572043122525185944417096179048435712678639585181197291045443339967223443140230725514561 : Int) * 1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561 := rfl
  have hBridge19 : (q11EdgeS001G019082F00LogP5 * (q11EdgeS001G019082F00LogY ^ 2)) = q11EdgeS001G019082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00LogY ^ 2) 5 q11EdgeS001G019082F00LogP5 q11EdgeS001G019082F00LogP6 q11EdgeS001G019082F00LogP5_exact hBridge19
def q11EdgeS001G019082F00LogPositive : QI := ⟨((1171781903175 : Rat) / 549755813888), ((146472737897 : Rat) / 68719476736)⟩
theorem q11EdgeS001G019082F00LogPositive_exact : logPos q11EdgeS001G019082F00LogArgument q11EdgeS001G019082F00LogK = q11EdgeS001G019082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082F00LogArgument q11EdgeS001G019082F00LogK q11EdgeS001G019082F00LogDown q11EdgeS001G019082F00LogUp q11EdgeS001G019082F00LogY q11EdgeS001G019082F00LogH0 q11EdgeS001G019082F00LogP6 q11EdgeS001G019082F00LogPositive
    q11EdgeS001G019082F00LogDown_exact q11EdgeS001G019082F00LogUp_exact q11EdgeS001G019082F00LogY_exact q11EdgeS001G019082F00LogH0_exact q11EdgeS001G019082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F00LogDown = N3.frac (289554735375) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G019082F00LogUp = N3.frac (1158218941501) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082F00LogY = N3.frac (14676828431) (564432642319) := rfl
  have hBridge7 : q11EdgeS001G019082F00LogH0 = N3.frac (1624891359838195261047477572117165625545776778777982166672781253077784607382292413412520095410578291612803126959818449844) (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495) := rfl
  have hBridge8 : q11EdgeS001G019082F00LogP6 = N3.frac (99904858588820538181875761993751900572043122525185944417096179048435712678639585181197291045443339967223443140230725514561) (1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (289554735375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289554735374 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (564432642319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564432642318 rfl
  have hInt15 : (0 : Int) * 564432642319 ≤ (14676828431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14676828431 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G019082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14676828431 : Int) * (1624891359838195261047477572117165625545776778777982166672781253077784607382292413412520095410578291612803126959818449844 : Int) * (916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905 : Int) = (23848251707359475767071085671284069316146156518748286100634056569015835380122601779128480667680808088494197777369566019268766714764 : Int) * 564432642319 * 1624525072765054966850861252198163748476605740971138610600318956575906893192002724851095863555819786561922947948758276495 := rfl
  have hBridge21 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogH0) = N3.frac (23848251707359475767071085671284069316146156518748286100634056569015835380122601779128480667680808088494197777369566019268766714764) (916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (23848251707359475767071085671284069316146156518748286100634056569015835380122601779128480667680808088494197777369566019268766714764 : Int) * (916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905 : Int) = (47696503414718951534142171342568138632292313037496572201268113138031670760245203558256961335361616176988395554739132038537533429528 : Int) * 1 * 916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogH0)) = N3.frac (47696503414718951534142171342568138632292313037496572201268113138031670760245203558256961335361616176988395554739132038537533429528) (916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (590143442257699932905820386769309656448910310571406759620391472648986275618125481910595385540464765621070988582162549525520602107034595992221708969770959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14676828431 : Int) * (99904858588820538181875761993751900572043122525185944417096179048435712678639585181197291045443339967223443140230725514561 : Int) * (590143442257699932905820386769309656448910310571406759620391472648986275618125481910595385540464765621070988582162549525520602107034595992221708969770959 : Int) = (1466286468931435813544475232539687138676047664435665582582422923119547793917604630189442687835944525030543638410250232131865989283791 : Int) * 564432642319 * 1045551582263325192599012816006173803362245777590677253157455462846455969089941520020920477972269954486290807222725757985965463190755032970561 := rfl
  have hBridge31 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) = N3.frac (1466286468931435813544475232539687138676047664435665582582422923119547793917604630189442687835944525030543638410250232131865989283791) (590143442257699932905820386769309656448910310571406759620391472648986275618125481910595385540464765621070988582162549525520602107034595992221708969770959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (564432642319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14676828431 : Int) * (14676828431 : Int) * (318584207715208189697761 : Int) = (215409292793009921761 : Int) * 564432642319 * 564432642319 := rfl
  have hBridge36 : (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) = N3.frac (215409292793009921761) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G019082F00LogY ^ 2) = (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogY) := pow_two q11EdgeS001G019082F00LogY
  have hBridge38 : (q11EdgeS001G019082F00LogY ^ 2) = N3.frac (215409292793009921761) (318584207715208189697761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 318584207715208189697761 - (215409292793009921761 : Int) * 1) * (318584207715208189697761 : Int) = (318368798422415179776000 : Int) * 1 * 318584207715208189697761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2)) = N3.frac (318368798422415179776000) (318584207715208189697761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (590143442257699932905820386769309656448910310571406759620391472648986275618125481910595385540464765621070988582162549525520602107034595992221708969770959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (318584207715208189697761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (589744419398234148991108981421345175560369793888578846996037114889830235513262497242706592256507884239525178752277503631793963573423379362272451231744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (318368798422415179776000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1466286468931435813544475232539687138676047664435665582582422923119547793917604630189442687835944525030543638410250232131865989283791 : Int) * 318584207715208189697761 * (589744419398234148991108981421345175560369793888578846996037114889830235513262497242706592256507884239525178752277503631793963573423379362272451231744000 : Int) = (1466286468931435813544475232539687138676047664435665582582422923119547793917604630189442687835944525030543638410250232131865989283791 : Int) * 590143442257699932905820386769309656448910310571406759620391472648986275618125481910595385540464765621070988582162549525520602107034595992221708969770959 * (318368798422415179776000 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) / ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2))) = N3.frac (1466286468931435813544475232539687138676047664435665582582422923119547793917604630189442687835944525030543638410250232131865989283791) (589744419398234148991108981421345175560369793888578846996037114889830235513262497242706592256507884239525178752277503631793963573423379362272451231744000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (589744419398234148991108981421345175560369793888578846996037114889830235513262497242706592256507884239525178752277503631793963573423379362272451231744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (294872209699117074495554490710672587780184896944289423498018557444915117756631248621353296128253942119762589376138751815896981786711689681136225615872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1466286468931435813544475232539687138676047664435665582582422923119547793917604630189442687835944525030543638410250232131865989283791 : Int) * (294872209699117074495554490710672587780184896944289423498018557444915117756631248621353296128253942119762589376138751815896981786711689681136225615872000 : Int) = (1466286468931435813544475232539687138676047664435665582582422923119547793917604630189442687835944525030543638410250232131865989283791 : Int) * 1 * 589744419398234148991108981421345175560369793888578846996037114889830235513262497242706592256507884239525178752277503631793963573423379362272451231744000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) / ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2)))) = N3.frac (1466286468931435813544475232539687138676047664435665582582422923119547793917604630189442687835944525030543638410250232131865989283791) (294872209699117074495554490710672587780184896944289423498018557444915117756631248621353296128253942119762589376138751815896981786711689681136225615872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G019082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G019082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G019082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G019082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1158218941501 : Int) * 274877906944 - (289554735375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G019082F00LogUp - q11EdgeS001G019082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158218941500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (289554735375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1158218941500 : Int) = (1 : Int) * 1099511627776 * (289554735375 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G019082F00LogUp - q11EdgeS001G019082F00LogDown) / q11EdgeS001G019082F00LogDown) = N3.frac (1) (1158218941500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (294872209699117074495554490710672587780184896944289423498018557444915117756631248621353296128253942119762589376138751815896981786711689681136225615872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1081198102230095939817033132605799488527344622129061219492734710631355431774314578278295419136931121105796161045842089991622266551276195497499493924864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((47696503414718951534142171342568138632292313037496572201268113138031670760245203558256961335361616176988395554739132038537533429528 : Int) * 294872209699117074495554490710672587780184896944289423498018557444915117756631248621353296128253942119762589376138751815896981786711689681136225615872000 - (1466286468931435813544475232539687138676047664435665582582422923119547793917604630189442687835944525030543638410250232131865989283791 : Int) * 916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905) * (1081198102230095939817033132605799488527344622129061219492734710631355431774314578278295419136931121105796161045842089991622266551276195497499493924864000 : Int) = (56241031411461833966328071274111997717278343585417298238020886085460282390712476500703184053318345427399483759724883457085835935772344004781972657165833 : Int) * 916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905 * 294872209699117074495554490710672587780184896944289423498018557444915117756631248621353296128253942119762589376138751815896981786711689681136225615872000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) / ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2))))) = N3.frac (56241031411461833966328071274111997717278343585417298238020886085460282390712476500703184053318345427399483759724883457085835935772344004781972657165833) (1081198102230095939817033132605799488527344622129061219492734710631355431774314578278295419136931121105796161045842089991622266551276195497499493924864000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G019082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1081198102230095939817033132605799488527344622129061219492734710631355431774314578278295419136931121105796161045842089991622266551276195497499493924864000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4124443444176086196201450853751371339902285088077778699847163050198957182976969063866788555667614445136246341880195960966576639371018201818464256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((56241031411461833966328071274111997717278343585417298238020886085460282390712476500703184053318345427399483759724883457085835935772344004781972657165833 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1081198102230095939817033132605799488527344622129061219492734710631355431774314578278295419136931121105796161045842089991622266551276195497499493924864000) * (4124443444176086196201450853751371339902285088077778699847163050198957182976969063866788555667614445136246341880195960966576639371018201818464256000000000000000000000 : Int) = (8791081542870046184883573810662353448804770412492765112169706577842576834528995306400638536604941763250162334095702977878257229600873076938503199789915018376299486881 : Int) * 1081198102230095939817033132605799488527344622129061219492734710631355431774314578278295419136931121105796161045842089991622266551276195497499493924864000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) / ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2))))) + ((q11EdgeS001G019082F00LogK : Rat) * L2.lo)) = N3.frac (8791081542870046184883573810662353448804770412492765112169706577842576834528995306400638536604941763250162334095702977878257229600873076938503199789915018376299486881) (4124443444176086196201450853751371339902285088077778699847163050198957182976969063866788555667614445136246341880195960966576639371018201818464256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (294872209699117074495554490710672587780184896944289423498018557444915117756631248621353296128253942119762589376138751815896981786711689681136225615872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3243594306690287819451099397817398465582033866387183658478204131894066295322943734834886257410793363317388483137526269974866799653828586492498481774592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((47696503414718951534142171342568138632292313037496572201268113138031670760245203558256961335361616176988395554739132038537533429528 : Int) * 294872209699117074495554490710672587780184896944289423498018557444915117756631248621353296128253942119762589376138751815896981786711689681136225615872000 + (1466286468931435813544475232539687138676047664435665582582422923119547793917604630189442687835944525030543638410250232131865989283791 : Int) * 916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905) * (3243594306690287819451099397817398465582033866387183658478204131894066295322943734834886257410793363317388483137526269974866799653828586492498481774592000 : Int) = (168723094234385501931242516138827581049813485872125011764935706873965489988950733810739603626142338146366190411565429921929467852342537121246969735740901 : Int) * 916934979334245718426906570979062611552488289332744643099140451484324148418088210187151964089582457079328778024399535017093239991905 * 294872209699117074495554490710672587780184896944289423498018557444915117756631248621353296128253942119762589376138751815896981786711689681136225615872000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) / ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2))))) = N3.frac (168723094234385501931242516138827581049813485872125011764935706873965489988950733810739603626142338146366190411565429921929467852342537121246969735740901) (3243594306690287819451099397817398465582033866387183658478204131894066295322943734834886257410793363317388483137526269974866799653828586492498481774592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3243594306690287819451099397817398465582033866387183658478204131894066295322943734834886257410793363317388483137526269974866799653828586492498481774592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158218941500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (360399367410031979939011044201933162842448207376353739830911570210451810591438192759431806378977040368598720348614029997207422183758731832499831308288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((168723094234385501931242516138827581049813485872125011764935706873965489988950733810739603626142338146366190411565429921929467852342537121246969735740901 : Int) * 1158218941500 + (1 : Int) * 3243594306690287819451099397817398465582033866387183658478204131894066295322943734834886257410793363317388483137526269974866799653828586492498481774592000) * (360399367410031979939011044201933162842448207376353739830911570210451810591438192759431806378977040368598720348614029997207422183758731832499831308288000 : Int) = (18747010470798444866339461494020572771563677323459167350877863640141745826907481781370572373085207288373284214021920126969659548467572550597646417432061 : Int) * 3243594306690287819451099397817398465582033866387183658478204131894066295322943734834886257410793363317388483137526269974866799653828586492498481774592000 * 1158218941500 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) / ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2))))) + ((q11EdgeS001G019082F00LogUp - q11EdgeS001G019082F00LogDown) / q11EdgeS001G019082F00LogDown)) = N3.frac (18747010470798444866339461494020572771563677323459167350877863640141745826907481781370572373085207288373284214021920126969659548467572550597646417432061) (360399367410031979939011044201933162842448207376353739830911570210451810591438192759431806378977040368598720348614029997207422183758731832499831308288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G019082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (360399367410031979939011044201933162842448207376353739830911570210451810591438192759431806378977040368598720348614029997207422183758731832499831308288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1374814481392028732067150284583790446634095029359259566615721016732985727658989687955596185222538148378748780626731986988858879790339400606154752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((18747010470798444866339461494020572771563677323459167350877863640141745826907481781370572373085207288373284214021920126969659548467572550597646417432061 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 360399367410031979939011044201933162842448207376353739830911570210451810591438192759431806378977040368598720348614029997207422183758731832499831308288000) * (1374814481392028732067150284583790446634095029359259566615721016732985727658989687955596185222538148378748780626731986988858879790339400606154752000000000000000000000 : Int) = (2930360514291202402402310028758890776189602562961935704351819737553045400567699583150725794348431998898831443848845967254712924180678268175700907644286678522401366133 : Int) * 360399367410031979939011044201933162842448207376353739830911570210451810591438192759431806378977040368598720348614029997207422183758731832499831308288000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) / ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2))))) + ((q11EdgeS001G019082F00LogUp - q11EdgeS001G019082F00LogDown) / q11EdgeS001G019082F00LogDown)) + ((q11EdgeS001G019082F00LogK : Rat) * L2.hi)) = N3.frac (2930360514291202402402310028758890776189602562961935704351819737553045400567699583150725794348431998898831443848845967254712924180678268175700907644286678522401366133) (1374814481392028732067150284583790446634095029359259566615721016732985727658989687955596185222538148378748780626731986988858879790339400606154752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4124443444176086196201450853751371339902285088077778699847163050198957182976969063866788555667614445136246341880195960966576639371018201818464256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2343563806350 : Int) * 4124443444176086196201450853751371339902285088077778699847163050198957182976969063866788555667614445136246341880195960966576639371018201818464256000000000000000000000 ≤ (8791081542870046184883573810662353448804770412492765112169706577842576834528995306400638536604941763250162334095702977878257229600873076938503199789915018376299486881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3981701958071811395586471344681719795479079638165705386641889073145987908582712117280704289124882929794464207206751183161440686614756347213177483634001319801867206656 rfl
  have hInt114 : (8791081542870046184883573810662353448804770412492765112169706577842576834528995306400638536604941763250162334095702977878257229600873076938503199789915018376299486881 : Int) * 1099511627776 < ((2343563806350 : Int)+1) * 4124443444176086196201450853751371339902285088077778699847163050198957182976969063866788555667614445136246341880195960966576639371018201818464256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142741486104274800614979509069651544423205449912073313205273977052969274394256946586084266542731515341782134673444777805135952756261854605286772365998680198132793343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) / ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2))))) + ((q11EdgeS001G019082F00LogK : Rat) * L2.lo))) = N3.frac (2343563806350) 1099511627776 := root129_rdn_cert (2343563806350 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1374814481392028732067150284583790446634095029359259566615721016732985727658989687955596185222538148378748780626731986988858879790339400606154752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2343563806352 : Int)-1) * 1374814481392028732067150284583790446634095029359259566615721016732985727658989687955596185222538148378748780626731986988858879790339400606154752000000000000000000000 < (2930360514291202402402310028758890776189602562961935704351819737553045400567699583150725794348431998898831443848845967254712924180678268175700907644286678522401366133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257547988398619074556555451271933669344007634772613333610268994761989529536445588248367414695488446113069185787077922048679246885695698823857536557944557300988510207 rfl
  have hInt118 : (2930360514291202402402310028758890776189602562961935704351819737553045400567699583150725794348431998898831443848845967254712924180678268175700907644286678522401366133 : Int) * 1099511627776 ≤ (2343563806352 : Int) * 1374814481392028732067150284583790446634095029359259566615721016732985727658989687955596185222538148378748780626731986988858879790339400606154752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117266492993409657510594833311856777290087394586646233005452021970996198122544099707228770527049702265679594839654064940179632904643701782297215442055442699011489792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) / ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2))))) + ((q11EdgeS001G019082F00LogUp - q11EdgeS001G019082F00LogDown) / q11EdgeS001G019082F00LogDown)) + ((q11EdgeS001G019082F00LogK : Rat) * L2.hi))) = N3.frac (2343563806352) 1099511627776 := root129_rup_cert (2343563806352 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G019082F00LogPositive.lo = N3.frac (1171781903175) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G019082F00LogPositive.hi = N3.frac (146472737897) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2343563806350 : Int) * 549755813888 = (1171781903175 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) / ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2))))) + ((q11EdgeS001G019082F00LogK : Rat) * L2.lo))) = q11EdgeS001G019082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2343563806352 : Int) * 68719476736 = (146472737897 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082F00LogY * q11EdgeS001G019082F00LogP6) / ((1 : Rat) - (q11EdgeS001G019082F00LogY ^ 2))))) + ((q11EdgeS001G019082F00LogUp - q11EdgeS001G019082F00LogDown) / q11EdgeS001G019082F00LogDown)) + ((q11EdgeS001G019082F00LogK : Rat) * L2.hi))) = q11EdgeS001G019082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G019082F00LogValue : QI := ⟨((1171781903175 : Rat) / 549755813888), ((146472737897 : Rat) / 68719476736)⟩
theorem q11EdgeS001G019082F00LogValue_exact : logI q11EdgeS001G019082F00LogArgument = q11EdgeS001G019082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082F00LogArgument q11EdgeS001G019082F00LogK q11EdgeS001G019082F00LogPositive q11EdgeS001G019082F00LogValue q11EdgeS001G019082F00LogK_exact q11EdgeS001G019082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F00LogArgument = N3.frac (826400272096010860649879986090394395845961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (826400272096010860649879986090394395845961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826400272096010860649879986090394395845960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082F00LogPositive.lo = N3.frac (1171781903175) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G019082F00LogPositive.hi = N3.frac (146472737897) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G019082F00LogValue.lo = N3.frac (1171781903175) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G019082F00LogValue.hi = N3.frac (146472737897) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1171781903175 : Int) * 549755813888 = (1171781903175 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G019082F00LogPositive.lo = q11EdgeS001G019082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (146472737897 : Int) * 68719476736 = (146472737897 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G019082F00LogPositive.hi = q11EdgeS001G019082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082F00AtanMagnitude : Rat := ((129782567831948411067 : Rat) / 4668700287500000000)
def q11EdgeS001G019082F00AtanReduced : Rat := ((4668700287500000000 : Rat) / 129782567831948411067)
def q11EdgeS001G019082F00AtanRatio : Rat := ((4668700287500000000 : Rat) / 129782567831948411067)
def q11EdgeS001G019082F00AtanDown : Rat := ((39553002675 : Rat) / 1099511627776)
def q11EdgeS001G019082F00AtanUp : Rat := ((9888250669 : Rat) / 274877906944)
def q11EdgeS001G019082F00AtanIndex : Nat := 0
theorem q11EdgeS001G019082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082F00AtanArgument = q11EdgeS001G019082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082F00AtanArgument = N3.frac (129782567831948411067) (4668700287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4668700287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668700287499999999 rfl
  have hInt5 : (0 : Int) * 4668700287500000000 ≤ (129782567831948411067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129782567831948411067 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082F00AtanMagnitude = N3.frac (129782567831948411067) (4668700287500000000) := rfl
  have hInt8 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129782567831948411067 : Int) * 4668700287500000000 = (129782567831948411067 : Int) * 4668700287500000000 := rfl
  have hBridge11 : q11EdgeS001G019082F00AtanArgument = q11EdgeS001G019082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082F00AtanMagnitude = q11EdgeS001G019082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G019082F00AtanMagnitude = N3.frac (129782567831948411067) (4668700287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4668700287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668700287499999999 rfl
  have hInt5 : (1 : Int) * 4668700287500000000 < (129782567831948411067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125113867544448411066 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129782567831948411067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (129782567831948411067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4668700287500000000 * (129782567831948411067 : Int) = (4668700287500000000 : Int) * 1 * (129782567831948411067 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082F00AtanMagnitude) = N3.frac (4668700287500000000) (129782567831948411067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082F00AtanReduced = N3.frac (4668700287500000000) (129782567831948411067) := rfl
  have hInt14 : (129782567831948411067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (129782567831948411067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4668700287500000000 : Int) * 129782567831948411067 = (4668700287500000000 : Int) * 129782567831948411067 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082F00AtanMagnitude) = q11EdgeS001G019082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082F00AtanIndex_exact : atIdx q11EdgeS001G019082F00AtanReduced = q11EdgeS001G019082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G019082F00AtanReduced = N3.frac (4668700287500000000) (129782567831948411067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (129782567831948411067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129782567831948411066 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4668700287500000000 : Int) * 8 < (1 : Int) * 129782567831948411067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92432965531948411066 rfl
  have hBridge13 : q11EdgeS001G019082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082F00AtanIndex]
theorem q11EdgeS001G019082F00AtanRatio_exact : (q11EdgeS001G019082F00AtanReduced - (q11EdgeS001G019082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082F00AtanReduced * ((q11EdgeS001G019082F00AtanIndex : Rat) / 4)) = q11EdgeS001G019082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G019082F00AtanReduced = N3.frac (4668700287500000000) (129782567831948411067) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (129782567831948411067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129782567831948411067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4668700287500000000 : Int) * 1 - (0 : Int) * 129782567831948411067) * (129782567831948411067 : Int) = (4668700287500000000 : Int) * 129782567831948411067 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082F00AtanReduced - ((q11EdgeS001G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4668700287500000000) (129782567831948411067) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (129782567831948411067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4668700287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 129782567831948411067 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082F00AtanReduced * ((q11EdgeS001G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082F00AtanReduced * ((q11EdgeS001G019082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129782567831948411067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129782567831948411067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4668700287500000000 : Int) * 1 * (129782567831948411067 : Int) = (4668700287500000000 : Int) * 129782567831948411067 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082F00AtanReduced - ((q11EdgeS001G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082F00AtanReduced * ((q11EdgeS001G019082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4668700287500000000) (129782567831948411067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082F00AtanRatio = N3.frac (4668700287500000000) (129782567831948411067) := rfl
  have hInt35 : (129782567831948411067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (129782567831948411067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4668700287500000000 : Int) * 129782567831948411067 = (4668700287500000000 : Int) * 129782567831948411067 := rfl
  have hBridge38 : ((q11EdgeS001G019082F00AtanReduced - ((q11EdgeS001G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082F00AtanReduced * ((q11EdgeS001G019082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082F00AtanDown_exact : rdn q11EdgeS001G019082F00AtanRatio = q11EdgeS001G019082F00AtanDown := by
  have hBridge1 : q11EdgeS001G019082F00AtanRatio = N3.frac (4668700287500000000) (129782567831948411067) := rfl
  have hInt2 : 0 < (129782567831948411067 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39553002675 : Int) * 129782567831948411067 ≤ (4668700287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81979732204949395775 rfl
  have hInt4 : (4668700287500000000 : Int) * 1099511627776 < ((39553002675 : Int)+1) * 129782567831948411067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47802835626999015291 rfl
  have hBridge5 : (rdn q11EdgeS001G019082F00AtanRatio) = N3.frac (39553002675) 1099511627776 := root129_rdn_cert (39553002675 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39553002675 : Int) * 1099511627776 = (39553002675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082F00AtanRatio) = q11EdgeS001G019082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082F00AtanUp_exact : rup q11EdgeS001G019082F00AtanRatio = q11EdgeS001G019082F00AtanUp := by
  have hBridge1 : q11EdgeS001G019082F00AtanRatio = N3.frac (4668700287500000000) (129782567831948411067) := rfl
  have hInt2 : 0 < (129782567831948411067 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39553002676 : Int)-1) * 129782567831948411067 < (4668700287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81979732204949395774 rfl
  have hInt4 : (4668700287500000000 : Int) * 1099511627776 ≤ (39553002676 : Int) * 129782567831948411067 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47802835626999015292 rfl
  have hBridge5 : (rup q11EdgeS001G019082F00AtanRatio) = N3.frac (39553002676) 1099511627776 := root129_rup_cert (39553002676 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082F00AtanUp = N3.frac (9888250669) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39553002676 : Int) * 274877906944 = (9888250669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082F00AtanRatio) = q11EdgeS001G019082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082F00AtanH0 : Rat := ((198747538806437368825486717052992095126799292459316523016761984363323925925413467997515725829683822079821972993542636120577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G019082F00AtanH1 : Rat := ((164343417054599109289429724794194232876425255810066913145491474331549442360862476567633296096951477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G019082F00AtanH2 : Rat := ((135921596684519975851745594223954073010481475077809660459919461839019725877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G019082F00AtanH3 : Rat := ((16060354089733566027340614627362962899843052037111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G019082F00AtanH4 : Rat := ((13284104055575443907367311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G019082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082F00AtanP1 : Rat := ((1564440020608557155625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G019082F00AtanP2 : Rat := ((2447472578081702737804578036662390469140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G019082F00AtanP3 : Rat := ((3828924050493017543352635556742800045884780070125828088134765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G019082F00AtanP4 : Rat := ((5990122020461896504655132672549322259398622936225013142672576474233337280426025390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G019082F00AtanP5 : Rat := ((9371186617139181395599575636911772277243646926021442682533928165884197109506167608557217812442779541015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G019082F00AtanP6 : Rat := ((14660659384443855957872714126248761400702572437935046999093616187156253835868331199752526013900427156005837845861911773681640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G019082F00AtanH6_exact : hsum (-q11EdgeS001G019082F00AtanDown ^ 2) 6 0 = q11EdgeS001G019082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge8 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (-1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082F00AtanH5_exact : hsum (-q11EdgeS001G019082F00AtanDown ^ 2) 5 1 = q11EdgeS001G019082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge8 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (-1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1564440020608557155625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH6)) = q11EdgeS001G019082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F00AtanDown ^ 2) 5 0 q11EdgeS001G019082F00AtanH6 q11EdgeS001G019082F00AtanH5 q11EdgeS001G019082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9a443ec6f8b5dcb1 : q11EdgeS001G019082F00AtanH4 = N3.frac (13284104055575443907367311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanH4_exact : hsum (-q11EdgeS001G019082F00AtanDown ^ 2) 4 2 = q11EdgeS001G019082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge8 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (-1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F00AtanH4 = N3.frac (13284104055575443907367311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a443ec6f8b5dcb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1564440020608557155625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1564440020608557155625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH5) = N3.frac (-1564440020608557155625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1564440020608557155625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284104055575443907367311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH5)) = N3.frac (13284104055575443907367311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284104055575443907367311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284104055575443907367311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH5)) = q11EdgeS001G019082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F00AtanDown ^ 2) 4 1 q11EdgeS001G019082F00AtanH5 q11EdgeS001G019082F00AtanH4 q11EdgeS001G019082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7ffc6a88c058ce03 : q11EdgeS001G019082F00AtanH3 = N3.frac (16060354089733566027340614627362962899843052037111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanH3_exact : hsum (-q11EdgeS001G019082F00AtanDown ^ 2) 3 3 = q11EdgeS001G019082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge8 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (-1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F00AtanH3 = N3.frac (16060354089733566027340614627362962899843052037111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ffc6a88c058ce03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F00AtanH4 = N3.frac (13284104055575443907367311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a443ec6f8b5dcb1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1564440020608557155625 : Int) * (13284104055575443907367311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2309131558052296128559790359450045196029419375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH4) = N3.frac (-2309131558052296128559790359450045196029419375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2309131558052296128559790359450045196029419375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16060354089733566027340614627362962899843052037111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH4)) = N3.frac (16060354089733566027340614627362962899843052037111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16060354089733566027340614627362962899843052037111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16060354089733566027340614627362962899843052037111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH4)) = q11EdgeS001G019082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F00AtanDown ^ 2) 3 2 q11EdgeS001G019082F00AtanH4 q11EdgeS001G019082F00AtanH3 q11EdgeS001G019082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1725d4ffa12b3d7b : q11EdgeS001G019082F00AtanH2 = N3.frac (135921596684519975851745594223954073010481475077809660459919461839019725877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanH2_exact : hsum (-q11EdgeS001G019082F00AtanDown ^ 2) 2 4 = q11EdgeS001G019082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge8 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (-1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F00AtanH2 = N3.frac (135921596684519975851745594223954073010481475077809660459919461839019725877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1725d4ffa12b3d7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F00AtanH3 = N3.frac (16060354089733566027340614627362962899843052037111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ffc6a88c058ce03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1564440020608557155625 : Int) * (16060354089733566027340614627362962899843052037111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-25125460683123505233662666650130541646956996322599863088843132102399375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH3) = N3.frac (-25125460683123505233662666650130541646956996322599863088843132102399375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-25125460683123505233662666650130541646956996322599863088843132102399375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135921596684519975851745594223954073010481475077809660459919461839019725877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH3)) = N3.frac (135921596684519975851745594223954073010481475077809660459919461839019725877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135921596684519975851745594223954073010481475077809660459919461839019725877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135921596684519975851745594223954073010481475077809660459919461839019725877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH3)) = q11EdgeS001G019082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F00AtanDown ^ 2) 2 3 q11EdgeS001G019082F00AtanH3 q11EdgeS001G019082F00AtanH2 q11EdgeS001G019082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ef71e9fff45e5303 : q11EdgeS001G019082F00AtanH1 = N3.frac (164343417054599109289429724794194232876425255810066913145491474331549442360862476567633296096951477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanH1_exact : hsum (-q11EdgeS001G019082F00AtanDown ^ 2) 1 5 = q11EdgeS001G019082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge8 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (-1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F00AtanH1 = N3.frac (164343417054599109289429724794194232876425255810066913145491474331549442360862476567633296096951477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef71e9fff45e5303
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F00AtanH2 = N3.frac (135921596684519975851745594223954073010481475077809660459919461839019725877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1725d4ffa12b3d7b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1564440020608557155625 : Int) * (135921596684519975851745594223954073010481475077809660459919461839019725877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-42528237103655684995648860287093315994330803798450046810243156920492174748948594711594865721625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH2) = N3.frac (-42528237103655684995648860287093315994330803798450046810243156920492174748948594711594865721625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-42528237103655684995648860287093315994330803798450046810243156920492174748948594711594865721625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164343417054599109289429724794194232876425255810066913145491474331549442360862476567633296096951477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH2)) = N3.frac (164343417054599109289429724794194232876425255810066913145491474331549442360862476567633296096951477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164343417054599109289429724794194232876425255810066913145491474331549442360862476567633296096951477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164343417054599109289429724794194232876425255810066913145491474331549442360862476567633296096951477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH2)) = q11EdgeS001G019082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F00AtanDown ^ 2) 1 4 q11EdgeS001G019082F00AtanH2 q11EdgeS001G019082F00AtanH1 q11EdgeS001G019082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9b276b27af0257de : q11EdgeS001G019082F00AtanH0 = N3.frac (198747538806437368825486717052992095126799292459316523016761984363323925925413467997515725829683822079821972993542636120577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanH0_exact : hsum (-q11EdgeS001G019082F00AtanDown ^ 2) 0 6 = q11EdgeS001G019082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge8 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (-1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F00AtanH0 = N3.frac (198747538806437368825486717052992095126799292459316523016761984363323925925413467997515725829683822079821972993542636120577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9b276b27af0257de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F00AtanH1 = N3.frac (164343417054599109289429724794194232876425255810066913145491474331549442360862476567633296096951477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ef71e9fff45e5303
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1564440020608557155625 : Int) * (164343417054599109289429724794194232876425255810066913145491474331549442360862476567633296096951477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-85701806254592578019059191239819196588053588533687471198786090305940969883303988966966372886790940742571248358920869375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH1) = N3.frac (-85701806254592578019059191239819196588053588533687471198786090305940969883303988966966372886790940742571248358920869375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-85701806254592578019059191239819196588053588533687471198786090305940969883303988966966372886790940742571248358920869375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198747538806437368825486717052992095126799292459316523016761984363323925925413467997515725829683822079821972993542636120577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH1)) = N3.frac (198747538806437368825486717052992095126799292459316523016761984363323925925413467997515725829683822079821972993542636120577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198747538806437368825486717052992095126799292459316523016761984363323925925413467997515725829683822079821972993542636120577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198747538806437368825486717052992095126799292459316523016761984363323925925413467997515725829683822079821972993542636120577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082F00AtanDown ^ 2)) * q11EdgeS001G019082F00AtanH1)) = q11EdgeS001G019082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F00AtanDown ^ 2) 0 5 q11EdgeS001G019082F00AtanH1 q11EdgeS001G019082F00AtanH0 q11EdgeS001G019082F00AtanH1_exact hBridge33
theorem q11EdgeS001G019082F00AtanP0_exact : (q11EdgeS001G019082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G019082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2deabcbdd44b4cc4 : q11EdgeS001G019082F00AtanP1 = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanP1_exact : (q11EdgeS001G019082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G019082F00AtanP1 = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2deabcbdd44b4cc4
  have hBridge2 : q11EdgeS001G019082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge10 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1564440020608557155625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F00AtanP0 * (q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1564440020608557155625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1564440020608557155625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F00AtanP0 * (q11EdgeS001G019082F00AtanDown ^ 2)) = q11EdgeS001G019082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00AtanDown ^ 2) 0 q11EdgeS001G019082F00AtanP0 q11EdgeS001G019082F00AtanP1 q11EdgeS001G019082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5fb4b2c2690dfea7 : q11EdgeS001G019082F00AtanP2 = N3.frac (2447472578081702737804578036662390469140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanP2_exact : (q11EdgeS001G019082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G019082F00AtanP2 = N3.frac (2447472578081702737804578036662390469140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5fb4b2c2690dfea7
  have hBridge2 : q11EdgeS001G019082F00AtanP1 = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2deabcbdd44b4cc4
  have hBridge3 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge10 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1564440020608557155625 : Int) * (1564440020608557155625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2447472578081702737804578036662390469140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F00AtanP1 * (q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (2447472578081702737804578036662390469140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2447472578081702737804578036662390469140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2447472578081702737804578036662390469140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F00AtanP1 * (q11EdgeS001G019082F00AtanDown ^ 2)) = q11EdgeS001G019082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00AtanDown ^ 2) 1 q11EdgeS001G019082F00AtanP1 q11EdgeS001G019082F00AtanP2 q11EdgeS001G019082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_56c0499b75f2e196 : q11EdgeS001G019082F00AtanP3 = N3.frac (3828924050493017543352635556742800045884780070125828088134765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanP3_exact : (q11EdgeS001G019082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G019082F00AtanP3 = N3.frac (3828924050493017543352635556742800045884780070125828088134765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_56c0499b75f2e196
  have hBridge2 : q11EdgeS001G019082F00AtanP2 = N3.frac (2447472578081702737804578036662390469140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5fb4b2c2690dfea7
  have hBridge3 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge10 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2447472578081702737804578036662390469140625 : Int) * (1564440020608557155625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3828924050493017543352635556742800045884780070125828088134765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F00AtanP2 * (q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (3828924050493017543352635556742800045884780070125828088134765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3828924050493017543352635556742800045884780070125828088134765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3828924050493017543352635556742800045884780070125828088134765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F00AtanP2 * (q11EdgeS001G019082F00AtanDown ^ 2)) = q11EdgeS001G019082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00AtanDown ^ 2) 2 q11EdgeS001G019082F00AtanP2 q11EdgeS001G019082F00AtanP3 q11EdgeS001G019082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_078bcde1629a98d2 : q11EdgeS001G019082F00AtanP4 = N3.frac (5990122020461896504655132672549322259398622936225013142672576474233337280426025390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanP4_exact : (q11EdgeS001G019082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G019082F00AtanP4 = N3.frac (5990122020461896504655132672549322259398622936225013142672576474233337280426025390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_078bcde1629a98d2
  have hBridge2 : q11EdgeS001G019082F00AtanP3 = N3.frac (3828924050493017543352635556742800045884780070125828088134765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_56c0499b75f2e196
  have hBridge3 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge10 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3828924050493017543352635556742800045884780070125828088134765625 : Int) * (1564440020608557155625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5990122020461896504655132672549322259398622936225013142672576474233337280426025390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F00AtanP3 * (q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (5990122020461896504655132672549322259398622936225013142672576474233337280426025390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5990122020461896504655132672549322259398622936225013142672576474233337280426025390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5990122020461896504655132672549322259398622936225013142672576474233337280426025390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F00AtanP3 * (q11EdgeS001G019082F00AtanDown ^ 2)) = q11EdgeS001G019082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00AtanDown ^ 2) 3 q11EdgeS001G019082F00AtanP3 q11EdgeS001G019082F00AtanP4 q11EdgeS001G019082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1808c7a71e99dbdc : q11EdgeS001G019082F00AtanP5 = N3.frac (9371186617139181395599575636911772277243646926021442682533928165884197109506167608557217812442779541015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanP5_exact : (q11EdgeS001G019082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G019082F00AtanP5 = N3.frac (9371186617139181395599575636911772277243646926021442682533928165884197109506167608557217812442779541015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1808c7a71e99dbdc
  have hBridge2 : q11EdgeS001G019082F00AtanP4 = N3.frac (5990122020461896504655132672549322259398622936225013142672576474233337280426025390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_078bcde1629a98d2
  have hBridge3 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge10 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5990122020461896504655132672549322259398622936225013142672576474233337280426025390625 : Int) * (1564440020608557155625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9371186617139181395599575636911772277243646926021442682533928165884197109506167608557217812442779541015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F00AtanP4 * (q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (9371186617139181395599575636911772277243646926021442682533928165884197109506167608557217812442779541015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9371186617139181395599575636911772277243646926021442682533928165884197109506167608557217812442779541015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9371186617139181395599575636911772277243646926021442682533928165884197109506167608557217812442779541015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F00AtanP4 * (q11EdgeS001G019082F00AtanDown ^ 2)) = q11EdgeS001G019082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00AtanDown ^ 2) 4 q11EdgeS001G019082F00AtanP4 q11EdgeS001G019082F00AtanP5 q11EdgeS001G019082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4738fa03f4939f1b : q11EdgeS001G019082F00AtanP6 = N3.frac (14660659384443855957872714126248761400702572437935046999093616187156253835868331199752526013900427156005837845861911773681640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanP6_exact : (q11EdgeS001G019082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G019082F00AtanP6 = N3.frac (14660659384443855957872714126248761400702572437935046999093616187156253835868331199752526013900427156005837845861911773681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4738fa03f4939f1b
  have hBridge2 : q11EdgeS001G019082F00AtanP5 = N3.frac (9371186617139181395599575636911772277243646926021442682533928165884197109506167608557217812442779541015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1808c7a71e99dbdc
  have hBridge3 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39553002675 : Int) * (39553002675 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1564440020608557155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F00AtanDown ^ 2) = (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanDown) := pow_two q11EdgeS001G019082F00AtanDown
  have hBridge10 : (q11EdgeS001G019082F00AtanDown ^ 2) = N3.frac (1564440020608557155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9371186617139181395599575636911772277243646926021442682533928165884197109506167608557217812442779541015625 : Int) * (1564440020608557155625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14660659384443855957872714126248761400702572437935046999093616187156253835868331199752526013900427156005837845861911773681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F00AtanP5 * (q11EdgeS001G019082F00AtanDown ^ 2)) = N3.frac (14660659384443855957872714126248761400702572437935046999093616187156253835868331199752526013900427156005837845861911773681640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14660659384443855957872714126248761400702572437935046999093616187156253835868331199752526013900427156005837845861911773681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14660659384443855957872714126248761400702572437935046999093616187156253835868331199752526013900427156005837845861911773681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F00AtanP5 * (q11EdgeS001G019082F00AtanDown ^ 2)) = q11EdgeS001G019082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F00AtanDown ^ 2) 5 q11EdgeS001G019082F00AtanP5 q11EdgeS001G019082F00AtanP6 q11EdgeS001G019082F00AtanP5_exact hBridge19
def q11EdgeS001G019082F00AtanSeries : QI := ⟨((123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425 : Rat) / (1001 * 2 ^ 520)), ((123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G019082F00AtanShifted : QI := ⟨((123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425 : Rat) / (1001 * 2 ^ 520)), ((123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G019082F00AtanPositive : QI := ⟨((502915033740151833231836433572696906476986683435284105557129634796910085369903962667193726300032676709477214935959724442910586756508515628851852333898278399024949459352593673 : Rat) / (95462799072265625 * 2 ^ 520)), ((502915033740449844096604072899270876280270327652783817124648626221112114641986322224877352182048595858199796280737892347248947564905461498002932464415188268797571234579045111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G019082F00AtanValue : QI := ⟨((1687572871777 : Rat) / 1099511627776), ((1687572871779 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_28db1ed4f4c73c70 : q11EdgeS001G019082F00AtanSeries.lo = N3.frac (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ee3073de271c715 : q11EdgeS001G019082F00AtanSeries.hi = N3.frac (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanSeries_exact : atser q11EdgeS001G019082F00AtanRatio = q11EdgeS001G019082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082F00AtanRatio q11EdgeS001G019082F00AtanDown q11EdgeS001G019082F00AtanUp q11EdgeS001G019082F00AtanH0 q11EdgeS001G019082F00AtanP6 q11EdgeS001G019082F00AtanSeries
    q11EdgeS001G019082F00AtanDown_exact q11EdgeS001G019082F00AtanUp_exact q11EdgeS001G019082F00AtanH0_exact q11EdgeS001G019082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F00AtanDown = N3.frac (39553002675) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082F00AtanUp = N3.frac (9888250669) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G019082F00AtanH0 = N3.frac (198747538806437368825486717052992095126799292459316523016761984363323925925413467997515725829683822079821972993542636120577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9b276b27af0257de
  have hBridge7 : q11EdgeS001G019082F00AtanP6 = N3.frac (14660659384443855957872714126248761400702572437935046999093616187156253835868331199752526013900427156005837845861911773681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4738fa03f4939f1b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39553002675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39553002675 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (39553002675 : Int) * (198747538806437368825486717052992095126799292459316523016761984363323925925413467997515725829683822079821972993542636120577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (7861061934060683556374437727773964455304146878831453763553685837360859414019380750186766397096050809127422561337369644203733703543475 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanH0) = N3.frac (7861061934060683556374437727773964455304146878831453763553685837360859414019380750186766397096050809127422561337369644203733703543475) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39553002675 : Int) * (14660659384443855957872714126248761400702572437935046999093616187156253835868331199752526013900427156005837845861911773681640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (579873099850171688089054149145027547397425594517026185431400523626014608613079114891597620765810682485141546632992434065043926239013671875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanP6) = N3.frac (579873099850171688089054149145027547397425594517026185431400523626014608613079114891597620765810682485141546632992434065043926239013671875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (579873099850171688089054149145027547397425594517026185431400523626014608613079114891597620765810682485141546632992434065043926239013671875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (579873099850171688089054149145027547397425594517026185431400523626014608613079114891597620765810682485141546632992434065043926239013671875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanP6) / (13 : Rat)) = N3.frac (579873099850171688089054149145027547397425594517026185431400523626014608613079114891597620765810682485141546632992434065043926239013671875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((7861061934060683556374437727773964455304146878831453763553685837360859414019380750186766397096050809127422561337369644203733703543475 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (579873099850171688089054149145027547397425594517026185431400523626014608613079114891597620765810682485141546632992434065043926239013671875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanH0) - ((q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanP6) / (13 : Rat))) = N3.frac (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((7861061934060683556374437727773964455304146878831453763553685837360859414019380750186766397096050809127422561337369644203733703543475 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (579873099850171688089054149145027547397425594517026185431400523626014608613079114891597620765810682485141546632992434065043926239013671875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (123544729641783760392813723839942052084679586452132951097740111392845688240952542886892924952063840007108674249429930028409026633644710774533043254655223755175 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanH0) + ((q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanP6) / (13 : Rat))) = N3.frac (123544729641783760392813723839942052084679586452132951097740111392845688240952542886892924952063840007108674249429930028409026633644710774533043254655223755175) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9888250669 : Int) * 1099511627776 - (39553002675 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G019082F00AtanUp - q11EdgeS001G019082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((123544729641783760392813723839942052084679586452132951097740111392845688240952542886892924952063840007108674249429930028409026633644710774533043254655223755175 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanH0) + ((q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G019082F00AtanUp - q11EdgeS001G019082F00AtanDown)) = N3.frac (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082F00AtanSeries.lo = N3.frac (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28db1ed4f4c73c70
  have hBridge52 : q11EdgeS001G019082F00AtanSeries.hi = N3.frac (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ee3073de271c715
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanH0) - ((q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanP6) / (13 : Rat))) = q11EdgeS001G019082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanH0) + ((q11EdgeS001G019082F00AtanDown * q11EdgeS001G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G019082F00AtanUp - q11EdgeS001G019082F00AtanDown)) = q11EdgeS001G019082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c13db9684b56c775 : q11EdgeS001G019082F00AtanShifted.lo = N3.frac (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24fae5bb1cfb60d4 : q11EdgeS001G019082F00AtanShifted.hi = N3.frac (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanShifted_exact : atanS q11EdgeS001G019082F00AtanReduced = q11EdgeS001G019082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082F00AtanReduced q11EdgeS001G019082F00AtanRatio q11EdgeS001G019082F00AtanIndex q11EdgeS001G019082F00AtanSeries q11EdgeS001G019082F00AtanShifted
    q11EdgeS001G019082F00AtanIndex_exact q11EdgeS001G019082F00AtanRatio_exact q11EdgeS001G019082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F00AtanSeries.lo = N3.frac (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28db1ed4f4c73c70
  have hBridge5 : q11EdgeS001G019082F00AtanSeries.hi = N3.frac (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ee3073de271c715
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082F00AtanSeries.lo) = N3.frac (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082F00AtanSeries.hi) = N3.frac (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082F00AtanShifted.lo = N3.frac (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c13db9684b56c775
  have hBridge17 : q11EdgeS001G019082F00AtanShifted.hi = N3.frac (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24fae5bb1cfb60d4
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082F00AtanSeries.lo) = q11EdgeS001G019082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082F00AtanSeries.hi) = q11EdgeS001G019082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d704717224a23b94 : q11EdgeS001G019082F00AtanPositive.lo = N3.frac (502915033740151833231836433572696906476986683435284105557129634796910085369903962667193726300032676709477214935959724442910586756508515628851852333898278399024949459352593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4abdfff9ba041750 : q11EdgeS001G019082F00AtanPositive.hi = N3.frac (502915033740449844096604072899270876280270327652783817124648626221112114641986322224877352182048595858199796280737892347248947564905461498002932464415188268797571234579045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F00AtanPositive_exact : atanP q11EdgeS001G019082F00AtanMagnitude = q11EdgeS001G019082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082F00AtanMagnitude q11EdgeS001G019082F00AtanReduced q11EdgeS001G019082F00AtanShifted q11EdgeS001G019082F00AtanPositive
    q11EdgeS001G019082F00AtanReduced_exact q11EdgeS001G019082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F00AtanMagnitude = N3.frac (129782567831948411067) (4668700287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4668700287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668700287499999999 rfl
  have hInt7 : (1 : Int) * 4668700287500000000 < (129782567831948411067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125113867544448411066 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082F00AtanShifted.lo = N3.frac (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c13db9684b56c775
  have hBridge24 : q11EdgeS001G019082F00AtanShifted.hi = N3.frac (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24fae5bb1cfb60d4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (123544729644908630691680032063555030911702545924187297838547747514855704357537539997451510337804266416275229712560916786461554663163054198188010828246820221351 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502915033740151833231836433572696906476986683435284105557129634796910085369903962667193726300032676709477214935959724442910586756508515628851852333898278399024949459352593673 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082F00AtanShifted.hi) = N3.frac (502915033740151833231836433572696906476986683435284105557129634796910085369903962667193726300032676709477214935959724442910586756508515628851852333898278399024949459352593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (123544729641783760303513266463015612118965247483798708798536569837223655684516862248486675225649656313802640651495084925697228452163875928516278613847118286425 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502915033740449844096604072899270876280270327652783817124648626221112114641986322224877352182048595858199796280737892347248947564905461498002932464415188268797571234579045111 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082F00AtanShifted.lo) = N3.frac (502915033740449844096604072899270876280270327652783817124648626221112114641986322224877352182048595858199796280737892347248947564905461498002932464415188268797571234579045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082F00AtanPositive.lo = N3.frac (502915033740151833231836433572696906476986683435284105557129634796910085369903962667193726300032676709477214935959724442910586756508515628851852333898278399024949459352593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d704717224a23b94
  have hBridge46 : q11EdgeS001G019082F00AtanPositive.hi = N3.frac (502915033740449844096604072899270876280270327652783817124648626221112114641986322224877352182048595858199796280737892347248947564905461498002932464415188268797571234579045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4abdfff9ba041750
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (502915033740151833231836433572696906476986683435284105557129634796910085369903962667193726300032676709477214935959724442910586756508515628851852333898278399024949459352593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502915033740151833231836433572696906476986683435284105557129634796910085369903962667193726300032676709477214935959724442910586756508515628851852333898278399024949459352593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082F00AtanShifted.hi) = q11EdgeS001G019082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (502915033740449844096604072899270876280270327652783817124648626221112114641986322224877352182048595858199796280737892347248947564905461498002932464415188268797571234579045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502915033740449844096604072899270876280270327652783817124648626221112114641986322224877352182048595858199796280737892347248947564905461498002932464415188268797571234579045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082F00AtanShifted.lo) = q11EdgeS001G019082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082F00AtanValue_exact : atanI q11EdgeS001G019082F00AtanArgument = q11EdgeS001G019082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082F00AtanArgument q11EdgeS001G019082F00AtanMagnitude q11EdgeS001G019082F00AtanPositive q11EdgeS001G019082F00AtanValue
    q11EdgeS001G019082F00AtanMagnitude_exact q11EdgeS001G019082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F00AtanArgument = N3.frac (129782567831948411067) (4668700287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4668700287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668700287499999999 rfl
  have hInt7 : (0 : Int) * 4668700287500000000 ≤ (129782567831948411067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129782567831948411067 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082F00AtanPositive.lo = N3.frac (502915033740151833231836433572696906476986683435284105557129634796910085369903962667193726300032676709477214935959724442910586756508515628851852333898278399024949459352593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d704717224a23b94
  have hBridge10 : q11EdgeS001G019082F00AtanPositive.hi = N3.frac (502915033740449844096604072899270876280270327652783817124648626221112114641986322224877352182048595858199796280737892347248947564905461498002932464415188268797571234579045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4abdfff9ba041750
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1687572871777 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (502915033740151833231836433572696906476986683435284105557129634796910085369903962667193726300032676709477214935959724442910586756508515628851852333898278399024949459352593673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 279597601676333151222200144168503580861597843240536919994645588447075244233833755295833140920082401531027373208242920440825232239421245351793387436282116088901416527748661248 rfl
  have hInt13 : (502915033740151833231836433572696906476986683435284105557129634796910085369903962667193726300032676709477214935959724442910586756508515628851852333898278399024949459352593673 : Int) * 1099511627776 < ((1687572871777 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48068798174070649966120144483939094275288025568373865432631877499347748786274167647982195321740604599776383872925842667197415140821882492844798175414421511098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G019082F00AtanPositive.lo) = N3.frac (1687572871777) 1099511627776 := root129_rdn_cert (1687572871777 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1687572871779 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (502915033740449844096604072899270876280270327652783817124648626221112114641986322224877352182048595858199796280737892347248947564905461498002932464415188268797571234579045111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 279597612841529874004097847194731069145069624844928925185525849330327801617360693909144792235033040845838086253183902052931786596441335080413305031761125567319828135344603135 rfl
  have hInt17 : (502915033740449844096604072899270876280270327652783817124648626221112114641986322224877352182048595858199796280737892347248947564905461498002932464415188268797571234579045111 : Int) * 1099511627776 ≤ (1687572871779 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48068787008873927184222441457711605991816243963981860241751616616095191402747229034670544006789965284965670827984861055090860783801792764224880579935412032680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G019082F00AtanPositive.hi) = N3.frac (1687572871779) 1099511627776 := root129_rup_cert (1687572871779 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082F00AtanValue.lo = N3.frac (1687572871777) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G019082F00AtanValue.hi = N3.frac (1687572871779) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687572871777 : Int) * 1099511627776 = (1687572871777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082F00AtanPositive.lo) = q11EdgeS001G019082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687572871779 : Int) * 1099511627776 = (1687572871779 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082F00AtanPositive.hi) = q11EdgeS001G019082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082F00 : EV := ⟨⟨((385778987905 : Rat) / 1099511627776), ((385778987909 : Rat) / 1099511627776)⟩, ⟨((1171781903175 : Rat) / 1099511627776), ((146472737897 : Rat) / 137438953472)⟩, ⟨((1687572871777 : Rat) / 1099511627776), ((1687572871779 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G019082F00AtU_exact : edge q11EdgeS001G019082F00U q11EdgeS001G019082Y = q11EdgeS001G019082F00 := by
  refine q11Edge082_exact q11EdgeS001G019082F00U q11EdgeS001G019082Y q11EdgeS001G019082F00LogArgument q11EdgeS001G019082F00AtanArgument q11EdgeS001G019082F00LogValue q11EdgeS001G019082F00AtanValue q11EdgeS001G019082F00
    q11EdgeS001G019082F00LogArgument_exact q11EdgeS001G019082F00AtanArgument_exact q11EdgeS001G019082F00LogValue_exact q11EdgeS001G019082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F00U = N3.frac (908477974823638877469) (313151729055571405000) := rfl
  have hBridge5 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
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
  have hInt17 : 0 < (313151729055571405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313151729055571404999 rfl
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (908477974823638877469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908477974823638877469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082F00LogValue.lo = N3.frac (1171781903175) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G019082F00LogValue.hi = N3.frac (146472737897) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1171781903175 : Int) * (1099511627776 : Int) = (1171781903175 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.lo) = N3.frac (1171781903175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (146472737897 : Int) * (137438953472 : Int) = (146472737897 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.hi) = N3.frac (146472737897) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082F00AtanValue.lo = N3.frac (1687572871777) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G019082F00AtanValue.hi = N3.frac (1687572871779) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1171781903175 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72270275399 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.lo) - (1 : Rat)) = N3.frac (72270275399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908477974823638877469 : Int) * (72270275399 : Int) * (344313967354760230673349345280000 : Int) = (65655953434430170130007846085131 : Int) * 313151729055571405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.lo) - (1 : Rat))) = N3.frac (65655953434430170130007846085131) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (1687572871777 : Int) * (2151962295967251441708433408 : Int) = (344696272884358523445078125 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082F00AtanValue.lo) = N3.frac (344696272884358523445078125) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((65655953434430170130007846085131 : Int) * 2151962295967251441708433408 + (344696272884358523445078125 : Int) * 344313967354760230673349345280000) * (344313967354760230673349345280000 : Int) = (120807357095927533881220346085131 : Int) * 344313967354760230673349345280000 * 2151962295967251441708433408 := rfl
  have hBridge57 : ((q11EdgeS001G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F00AtanValue.lo)) = N3.frac (120807357095927533881220346085131) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((146472737897 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (9033784425 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.hi) - (1 : Rat)) = N3.frac (9033784425) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1721569836773801153366746726400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908477974823638877469 : Int) * (9033784425 : Int) * (1721569836773801153366746726400 : Int) = (328279767176693240524157424813 : Int) * 313151729055571405000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.hi) - (1 : Rat))) = N3.frac (328279767176693240524157424813) (1721569836773801153366746726400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (1687572871779 : Int) * (2151962295967251441708433408 : Int) = (344696272884767034720234375 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082F00AtanValue.hi) = N3.frac (344696272884767034720234375) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1721569836773801153366746726400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1721569836773801153366746726400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((328279767176693240524157424813 : Int) * 2151962295967251441708433408 + (344696272884767034720234375 : Int) * 1721569836773801153366746726400) * (1721569836773801153366746726400 : Int) = (604036785484506868300344924813 : Int) * 1721569836773801153366746726400 * 2151962295967251441708433408 := rfl
  have hBridge77 : ((q11EdgeS001G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F00AtanValue.hi)) = N3.frac (604036785484506868300344924813) (1721569836773801153366746726400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344313967354760230673349345280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (385778987905 : Int) * 344313967354760230673349345280000 ≤ (120807357095927533881220346085131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185175085168926682779666041798656 rfl
  have hInt80 : (120807357095927533881220346085131 : Int) * 1099511627776 < ((385778987905 : Int)+1) * 344313967354760230673349345280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159138882185833547893683303481343 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F00AtanValue.lo))) = N3.frac (385778987905) 1099511627776 := root129_rdn_cert (385778987905 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1721569836773801153366746726400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((385778987909 : Int)-1) * 1721569836773801153366746726400 < (604036785484506868300344924813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114906717697663890237778034687 rfl
  have hInt84 : (604036785484506868300344924813 : Int) * 1099511627776 ≤ (385778987909 : Int) * 1721569836773801153366746726400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 606663119076137263128968691712 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F00AtanValue.hi))) = N3.frac (385778987909) 1099511627776 := root129_rup_cert (385778987909 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082F00.g.lo = N3.frac (385778987905) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (385778987905 : Int) * 1099511627776 = (385778987905 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F00AtanValue.lo))) = q11EdgeS001G019082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082F00.g.hi = N3.frac (385778987909) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (385778987909 : Int) * 1099511627776 = (385778987909 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F00AtanValue.hi))) = q11EdgeS001G019082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082F00.l.lo = N3.frac (1171781903175) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1171781903175 : Int) * 1099511627776 = (1171781903175 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.lo) = q11EdgeS001G019082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082F00.l.hi = N3.frac (146472737897) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (146472737897 : Int) * 137438953472 = (146472737897 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F00LogValue.hi) = q11EdgeS001G019082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082F00.a.lo = N3.frac (1687572871777) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687572871777 : Int) * 1099511627776 = (1687572871777 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G019082F00AtanValue.lo = q11EdgeS001G019082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082F00.a.hi = N3.frac (1687572871779) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687572871779 : Int) * 1099511627776 = (1687572871779 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G019082F00AtanValue.hi = q11EdgeS001G019082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082F00_exact : edge (q11EdgeS001G019082X + frequencyEdge 0) q11EdgeS001G019082Y = q11EdgeS001G019082F00 := by
  rw [q11EdgeS001G019082F00U_exact]
  exact q11EdgeS001G019082F00AtU_exact

end Li2Lean.P0.Q11Data
end
