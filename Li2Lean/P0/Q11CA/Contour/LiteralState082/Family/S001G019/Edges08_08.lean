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
def q11EdgeS001G019082P08U : Rat := ((360462448976388918719 : Rat) / 313151729055571405000)
def q11EdgeS001G019082P08LogArgument : Rat := ((131001218478406411186539098821257988600961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082P08AtanArgument : Rat := ((51494635568055559817 : Rat) / 4668700287500000000)
theorem q11EdgeS001G019082P08U_exact : q11EdgeS001G019082X - pinnedEdge 8 = q11EdgeS001G019082P08U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 32 - (40 : Int) * 313151729055571405000) * (313151729055571405000 : Int) = (360462448976388918719 : Int) * 313151729055571405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G019082X - pinnedEdge 8) = N3.frac (360462448976388918719) (313151729055571405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082P08U = N3.frac (360462448976388918719) (313151729055571405000) := rfl
  have hInt9 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (360462448976388918719 : Int) * 313151729055571405000 = (360462448976388918719 : Int) * 313151729055571405000 := rfl
  have hBridge12 : (q11EdgeS001G019082X - pinnedEdge 8) = q11EdgeS001G019082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082P08LogArgument_exact : q11EdgeS001G019082P08U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082P08LogArgument := by
  have hBridge1 : q11EdgeS001G019082P08U = N3.frac (360462448976388918719) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (360462448976388918719 : Int) * (360462448976388918719 : Int) * (98064005410494004120506671053674025000000 : Int) = (129933177122055784636382848821257988600961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082P08U * q11EdgeS001G019082P08U) = N3.frac (129933177122055784636382848821257988600961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08U ^ 2) = (q11EdgeS001G019082P08U * q11EdgeS001G019082P08U) := pow_two q11EdgeS001G019082P08U
  have hBridge8 : (q11EdgeS001G019082P08U ^ 2) = N3.frac (129933177122055784636382848821257988600961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((129933177122055784636382848821257988600961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (131001218478406411186539098821257988600961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082P08U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (131001218478406411186539098821257988600961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082P08LogArgument = N3.frac (131001218478406411186539098821257988600961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131001218478406411186539098821257988600961 : Int) * 98064005410494004120506671053674025000000 = (131001218478406411186539098821257988600961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082P08U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082P08AtanArgument_exact : q11EdgeS001G019082P08U / q11EdgeS001G019082Y = q11EdgeS001G019082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G019082P08U = N3.frac (360462448976388918719) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (360462448976388918719 : Int) * 62630345811114281 * (4668700287500000000 : Int) = (51494635568055559817 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082P08U / q11EdgeS001G019082Y) = N3.frac (51494635568055559817) (4668700287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082P08AtanArgument = N3.frac (51494635568055559817) (4668700287500000000) := rfl
  have hInt10 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51494635568055559817 : Int) * 4668700287500000000 = (51494635568055559817 : Int) * 4668700287500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082P08U / q11EdgeS001G019082Y) = q11EdgeS001G019082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082P08LogK : Int := 1
def q11EdgeS001G019082P08LogDown : Rat := ((734404853069 : Rat) / 1099511627776)
def q11EdgeS001G019082P08LogUp : Rat := ((367202426535 : Rat) / 549755813888)
def q11EdgeS001G019082P08LogY : Rat := ((-365106774707 : Rat) / 1833916480845)
theorem q11EdgeS001G019082P08LogK_exact : logRed q11EdgeS001G019082P08LogArgument = q11EdgeS001G019082P08LogK := by
  have hBridge1 : q11EdgeS001G019082P08LogArgument = N3.frac (131001218478406411186539098821257988600961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8483867362320995636284390887172580455359 : Int) * 131001218478406411186539098821257988600961 + (11333383306351279243182998533617652099789 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082P08LogArgument.num = (131001218478406411186539098821257988600961 : Int) ∧ q11EdgeS001G019082P08LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (-8483867362320995636284390887172580455359) (11333383306351279243182998533617652099789) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 131001218478406411186539098821257988600961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (131001218478406411186539098821257988600961 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 131001218478406411186539098821257988600961 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98064005410494004120506671053674025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98064005410494004120506671053674025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98064005410494004120506671053674025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131001218478406411186539098821257988600961 : Int) * 1 * (98064005410494004120506671053674025000000 : Int) = (131001218478406411186539098821257988600961 : Int) * 98064005410494004120506671053674025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082P08LogArgument / pow2z (0 : Int)) = N3.frac (131001218478406411186539098821257988600961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt41 : (4 : Int) * 98064005410494004120506671053674025000000 < (131001218478406411186539098821257988600961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 747633793243217077590612249077865802882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G019082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G019082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 131001218478406411186539098821257988600961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G019082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G019082P08LogDown_exact : rdn (q11EdgeS001G019082P08LogArgument / pow2z q11EdgeS001G019082P08LogK) = q11EdgeS001G019082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P08LogArgument = N3.frac (131001218478406411186539098821257988600961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196128010820988008241013342107348050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131001218478406411186539098821257988600961 : Int) * 1 * (196128010820988008241013342107348050000000 : Int) = (131001218478406411186539098821257988600961 : Int) * 98064005410494004120506671053674025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P08LogArgument / pow2z q11EdgeS001G019082P08LogK) = N3.frac (131001218478406411186539098821257988600961) (196128010820988008241013342107348050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196128010820988008241013342107348050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734404853069 : Int) * 196128010820988008241013342107348050000000 ≤ (131001218478406411186539098821257988600961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129102816533615474813918433192616577892736 rfl
  have hInt18 : (131001218478406411186539098821257988600961 : Int) * 1099511627776 < ((734404853069 : Int)+1) * 196128010820988008241013342107348050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67025194287372533427094908914731472107263 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082P08LogArgument / pow2z q11EdgeS001G019082P08LogK)) = N3.frac (734404853069) 1099511627776 := root129_rdn_cert (734404853069 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P08LogDown = N3.frac (734404853069) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734404853069 : Int) * 1099511627776 = (734404853069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082P08LogArgument / pow2z q11EdgeS001G019082P08LogK)) = q11EdgeS001G019082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P08LogUp_exact : rup (q11EdgeS001G019082P08LogArgument / pow2z q11EdgeS001G019082P08LogK) = q11EdgeS001G019082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P08LogArgument = N3.frac (131001218478406411186539098821257988600961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196128010820988008241013342107348050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131001218478406411186539098821257988600961 : Int) * 1 * (196128010820988008241013342107348050000000 : Int) = (131001218478406411186539098821257988600961 : Int) * 98064005410494004120506671053674025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P08LogArgument / pow2z q11EdgeS001G019082P08LogK) = N3.frac (131001218478406411186539098821257988600961) (196128010820988008241013342107348050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196128010820988008241013342107348050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734404853070 : Int)-1) * 196128010820988008241013342107348050000000 < (131001218478406411186539098821257988600961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129102816533615474813918433192616577892735 rfl
  have hInt18 : (131001218478406411186539098821257988600961 : Int) * 1099511627776 ≤ (734404853070 : Int) * 196128010820988008241013342107348050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67025194287372533427094908914731472107264 rfl
  have hBridge19 : (rup (q11EdgeS001G019082P08LogArgument / pow2z q11EdgeS001G019082P08LogK)) = N3.frac (734404853070) 1099511627776 := root129_rup_cert (734404853070 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P08LogUp = N3.frac (367202426535) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734404853070 : Int) * 549755813888 = (367202426535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082P08LogArgument / pow2z q11EdgeS001G019082P08LogK)) = q11EdgeS001G019082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P08LogY_exact : logCoordinate q11EdgeS001G019082P08LogDown = q11EdgeS001G019082P08LogY := by
  have hBridge1 : q11EdgeS001G019082P08LogDown = N3.frac (734404853069) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734404853069 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365106774707 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082P08LogDown - (1 : Rat)) = N3.frac (-365106774707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734404853069 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833916480845 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082P08LogDown + (1 : Rat)) = N3.frac (1833916480845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365106774707 : Int) * 1099511627776 * (1833916480845 : Int) = (-365106774707 : Int) * 1099511627776 * (1833916480845 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082P08LogDown - (1 : Rat)) / (q11EdgeS001G019082P08LogDown + (1 : Rat))) = N3.frac (-365106774707) (1833916480845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082P08LogDown = ((q11EdgeS001G019082P08LogDown - (1 : Rat)) / (q11EdgeS001G019082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082P08LogDown = N3.frac (-365106774707) (1833916480845) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt23 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365106774707 : Int) * 1833916480845 = (-365106774707 : Int) * 1833916480845 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082P08LogDown = q11EdgeS001G019082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082P08LogH0 : Rat := ((11194476609994437287115553061236404160312112634529510524360777280926641660842019936285619253966031024660052247799016996614356 : Rat) / 11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375)
def q11EdgeS001G019082P08LogH1 : Rat := ((1121466597258609906525600092583855050641960121645877148773324942145866259517177679393910683378253669 : Rat) / 3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375)
def q11EdgeS001G019082P08LogH2 : Rat := ((200993298828786736144269922938681738751621788606413825149227153991631057056 : Rat) / 976442762758052463280260225995201972312923996118028627601149210014994984375)
def q11EdgeS001G019082P08LogH3 : Rat := ((42795346841965203714863997738952291511926280403469 : Rat) / 290327172182379474668496639688998718691900453649375)
def q11EdgeS001G019082P08LogH4 : Rat := ((1414647142899871639462108 : Rat) / 12331915415288000590351425)
def q11EdgeS001G019082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P08LogP1 : Rat := ((133302956936948054935849 : Rat) / 3363249658714909251914025)
def q11EdgeS001G019082P08LogP2 : Rat := ((17769678328133827560669781787358715651505350801 : Rat) / 11311448266845953558512856091779170858125991700625)
def q11EdgeS001G019082P08LogP3 : Rat := ((2368750664958642723812250130376713599804774157125415043329922295765049 : Rat) / 38043224523041005062867281532280596323880155692910206270174644546038765625)
def q11EdgeS001G019082P08LogP4 : Rat := ((315761467885349020993063762998629371874055984572561260094592674237746231058383552334071341601 : Rat) / 127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625)
def q11EdgeS001G019082P08LogP5 : Rat := ((42091937355868186748947769393492955406055646636156199332972756639499964125918260236619811685071563034514525419954249 : Rat) / 430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625)
def q11EdgeS001G019082P08LogP6 : Rat := ((5610979712742012074057068087246023902493403866634684604070464581379036937837152553087007164826370444395792245006299397707094469320209972401 : Rat) / 1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625)
theorem q11EdgeS001G019082P08LogH6_exact : hsum (q11EdgeS001G019082P08LogY ^ 2) 6 0 = q11EdgeS001G019082P08LogH6 := by
  have hBridge1 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt2 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge6 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge8 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082P08LogH5_exact : hsum (q11EdgeS001G019082P08LogY ^ 2) 5 1 = q11EdgeS001G019082P08LogH5 := by
  have hBridge1 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt2 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge6 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge8 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133302956936948054935849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3363249658714909251914025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH6)) = q11EdgeS001G019082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 5 0 q11EdgeS001G019082P08LogH6 q11EdgeS001G019082P08LogH5 q11EdgeS001G019082P08LogH6_exact hBridge32
theorem q11EdgeS001G019082P08LogH4_exact : hsum (q11EdgeS001G019082P08LogY ^ 2) 4 2 = q11EdgeS001G019082P08LogH4 := by
  have hBridge1 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt2 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge6 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge8 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P08LogH4 = N3.frac (1414647142899871639462108) (12331915415288000590351425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36995746245864001771054275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133302956936948054935849 : Int) * (1 : Int) * (36995746245864001771054275 : Int) = (133302956936948054935849 : Int) * 3363249658714909251914025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH5) = N3.frac (133302956936948054935849) (36995746245864001771054275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36995746245864001771054275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12331915415288000590351425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36995746245864001771054275 + (133302956936948054935849 : Int) * 9) * (12331915415288000590351425 : Int) = (1414647142899871639462108 : Int) * 9 * 36995746245864001771054275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH5)) = N3.frac (1414647142899871639462108) (12331915415288000590351425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12331915415288000590351425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12331915415288000590351425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1414647142899871639462108 : Int) * 12331915415288000590351425 = (1414647142899871639462108 : Int) * 12331915415288000590351425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH5)) = q11EdgeS001G019082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 4 1 q11EdgeS001G019082P08LogH5 q11EdgeS001G019082P08LogH4 q11EdgeS001G019082P08LogH5_exact hBridge32
theorem q11EdgeS001G019082P08LogH3_exact : hsum (q11EdgeS001G019082P08LogY ^ 2) 3 3 = q11EdgeS001G019082P08LogH3 := by
  have hBridge1 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt2 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge6 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge8 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P08LogH3 = N3.frac (42795346841965203714863997738952291511926280403469) (290327172182379474668496639688998718691900453649375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P08LogH4 = N3.frac (1414647142899871639462108) (12331915415288000590351425) := rfl
  have hInt19 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12331915415288000590351425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41475310311768496381213805669856959813128636235625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133302956936948054935849 : Int) * (1414647142899871639462108 : Int) * (41475310311768496381213805669856959813128636235625 : Int) = (188576647170958190521456009870761671256806309692 : Int) * 3363249658714909251914025 * 12331915415288000590351425 := rfl
  have hBridge23 : ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH4) = N3.frac (188576647170958190521456009870761671256806309692) (41475310311768496381213805669856959813128636235625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41475310311768496381213805669856959813128636235625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (290327172182379474668496639688998718691900453649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41475310311768496381213805669856959813128636235625 + (188576647170958190521456009870761671256806309692 : Int) * 7) * (290327172182379474668496639688998718691900453649375 : Int) = (42795346841965203714863997738952291511926280403469 : Int) * 7 * 41475310311768496381213805669856959813128636235625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH4)) = N3.frac (42795346841965203714863997738952291511926280403469) (290327172182379474668496639688998718691900453649375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290327172182379474668496639688998718691900453649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290327172182379474668496639688998718691900453649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42795346841965203714863997738952291511926280403469 : Int) * 290327172182379474668496639688998718691900453649375 = (42795346841965203714863997738952291511926280403469 : Int) * 290327172182379474668496639688998718691900453649375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH4)) = q11EdgeS001G019082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 3 2 q11EdgeS001G019082P08LogH4 q11EdgeS001G019082P08LogH3 q11EdgeS001G019082P08LogH4_exact hBridge32
theorem q11EdgeS001G019082P08LogH2_exact : hsum (q11EdgeS001G019082P08LogY ^ 2) 2 4 = q11EdgeS001G019082P08LogH2 := by
  have hBridge1 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt2 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge6 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge8 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P08LogH2 = N3.frac (200993298828786736144269922938681738751621788606413825149227153991631057056) (976442762758052463280260225995201972312923996118028627601149210014994984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P08LogH3 = N3.frac (42795346841965203714863997738952291511926280403469) (290327172182379474668496639688998718691900453649375) := rfl
  have hInt19 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (290327172182379474668496639688998718691900453649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (976442762758052463280260225995201972312923996118028627601149210014994984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133302956936948054935849 : Int) * (42795346841965203714863997738952291511926280403469 : Int) * (976442762758052463280260225995201972312923996118028627601149210014994984375 : Int) = (5704746277176243488217877739641344289036989382808099628997311988632060181 : Int) * 3363249658714909251914025 * 290327172182379474668496639688998718691900453649375 := rfl
  have hBridge23 : ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH3) = N3.frac (5704746277176243488217877739641344289036989382808099628997311988632060181) (976442762758052463280260225995201972312923996118028627601149210014994984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (976442762758052463280260225995201972312923996118028627601149210014994984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (976442762758052463280260225995201972312923996118028627601149210014994984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 976442762758052463280260225995201972312923996118028627601149210014994984375 + (5704746277176243488217877739641344289036989382808099628997311988632060181 : Int) * 5) * (976442762758052463280260225995201972312923996118028627601149210014994984375 : Int) = (200993298828786736144269922938681738751621788606413825149227153991631057056 : Int) * 5 * 976442762758052463280260225995201972312923996118028627601149210014994984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH3)) = N3.frac (200993298828786736144269922938681738751621788606413825149227153991631057056) (976442762758052463280260225995201972312923996118028627601149210014994984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (976442762758052463280260225995201972312923996118028627601149210014994984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (976442762758052463280260225995201972312923996118028627601149210014994984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200993298828786736144269922938681738751621788606413825149227153991631057056 : Int) * 976442762758052463280260225995201972312923996118028627601149210014994984375 = (200993298828786736144269922938681738751621788606413825149227153991631057056 : Int) * 976442762758052463280260225995201972312923996118028627601149210014994984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH3)) = q11EdgeS001G019082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 2 3 q11EdgeS001G019082P08LogH3 q11EdgeS001G019082P08LogH2 q11EdgeS001G019082P08LogH3_exact hBridge32
theorem q11EdgeS001G019082P08LogH1_exact : hsum (q11EdgeS001G019082P08LogY ^ 2) 1 5 = q11EdgeS001G019082P08LogH1 := by
  have hBridge1 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt2 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge6 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge8 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P08LogH1 = N3.frac (1121466597258609906525600092583855050641960121645877148773324942145866259517177679393910683378253669) (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P08LogH2 = N3.frac (200993298828786736144269922938681738751621788606413825149227153991631057056) (976442762758052463280260225995201972312923996118028627601149210014994984375) := rfl
  have hInt19 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (976442762758052463280260225995201972312923996118028627601149210014994984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133302956936948054935849 : Int) * (200993298828786736144269922938681738751621788606413825149227153991631057056 : Int) * (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 : Int) = (26793001058388890214394812516624888300817613776152874159404425380340032555465591566496102138800544 : Int) * 3363249658714909251914025 * 976442762758052463280260225995201972312923996118028627601149210014994984375 := rfl
  have hBridge23 : ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH2) = N3.frac (26793001058388890214394812516624888300817613776152874159404425380340032555465591566496102138800544) (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 + (26793001058388890214394812516624888300817613776152874159404425380340032555465591566496102138800544 : Int) * 3) * (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 : Int) = (1121466597258609906525600092583855050641960121645877148773324942145866259517177679393910683378253669 : Int) * 3 * 3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH2)) = N3.frac (1121466597258609906525600092583855050641960121645877148773324942145866259517177679393910683378253669) (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1121466597258609906525600092583855050641960121645877148773324942145866259517177679393910683378253669 : Int) * 3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 = (1121466597258609906525600092583855050641960121645877148773324942145866259517177679393910683378253669 : Int) * 3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH2)) = q11EdgeS001G019082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 1 4 q11EdgeS001G019082P08LogH2 q11EdgeS001G019082P08LogH1 q11EdgeS001G019082P08LogH2_exact hBridge32
theorem q11EdgeS001G019082P08LogH0_exact : hsum (q11EdgeS001G019082P08LogY ^ 2) 0 6 = q11EdgeS001G019082P08LogH0 := by
  have hBridge1 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt2 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge6 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge8 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P08LogH0 = N3.frac (11194476609994437287115553061236404160312112634529510524360777280926641660842019936285619253966031024660052247799016996614356) (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P08LogH1 = N3.frac (1121466597258609906525600092583855050641960121645877148773324942145866259517177679393910683378253669) (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375) := rfl
  have hInt19 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133302956936948054935849 : Int) * (1121466597258609906525600092583855050641960121645877148773324942145866259517177679393910683378253669 : Int) * (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 : Int) = (149494813520590143967725862257457286466842124411079161154271598284980731029902267221573981877553008519722404216765443879981 : Int) * 3363249658714909251914025 * 3284020788600663048933615840201690487023427523609172823841761550296578680885136263482243743718359375 := rfl
  have hBridge23 : ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH1) = N3.frac (149494813520590143967725862257457286466842124411079161154271598284980731029902267221573981877553008519722404216765443879981) (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 + (149494813520590143967725862257457286466842124411079161154271598284980731029902267221573981877553008519722404216765443879981 : Int) * 1) * (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 : Int) = (11194476609994437287115553061236404160312112634529510524360777280926641660842019936285619253966031024660052247799016996614356 : Int) * 1 * 11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH1)) = N3.frac (11194476609994437287115553061236404160312112634529510524360777280926641660842019936285619253966031024660052247799016996614356) (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11194476609994437287115553061236404160312112634529510524360777280926641660842019936285619253966031024660052247799016996614356 : Int) * 11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 = (11194476609994437287115553061236404160312112634529510524360777280926641660842019936285619253966031024660052247799016996614356 : Int) * 11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P08LogY ^ 2) * q11EdgeS001G019082P08LogH1)) = q11EdgeS001G019082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 0 5 q11EdgeS001G019082P08LogH1 q11EdgeS001G019082P08LogH0 q11EdgeS001G019082P08LogH1_exact hBridge32
theorem q11EdgeS001G019082P08LogP0_exact : (q11EdgeS001G019082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P08LogP0 := by
  have hBridge1 : q11EdgeS001G019082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082P08LogP1_exact : (q11EdgeS001G019082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P08LogP1 := by
  have hBridge1 : q11EdgeS001G019082P08LogP1 = N3.frac (133302956936948054935849) (3363249658714909251914025) := rfl
  have hBridge2 : q11EdgeS001G019082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt4 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge8 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge10 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133302956936948054935849 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1 * 3363249658714909251914025 := rfl
  have hBridge15 : (q11EdgeS001G019082P08LogP0 * (q11EdgeS001G019082P08LogY ^ 2)) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133302956936948054935849 : Int) * 3363249658714909251914025 = (133302956936948054935849 : Int) * 3363249658714909251914025 := rfl
  have hBridge19 : (q11EdgeS001G019082P08LogP0 * (q11EdgeS001G019082P08LogY ^ 2)) = q11EdgeS001G019082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 0 q11EdgeS001G019082P08LogP0 q11EdgeS001G019082P08LogP1 q11EdgeS001G019082P08LogP0_exact hBridge19
theorem q11EdgeS001G019082P08LogP2_exact : (q11EdgeS001G019082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P08LogP2 := by
  have hBridge1 : q11EdgeS001G019082P08LogP2 = N3.frac (17769678328133827560669781787358715651505350801) (11311448266845953558512856091779170858125991700625) := rfl
  have hBridge2 : q11EdgeS001G019082P08LogP1 = N3.frac (133302956936948054935849) (3363249658714909251914025) := rfl
  have hBridge3 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt4 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge8 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge10 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge9.trans hBridge8
  have hInt11 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11311448266845953558512856091779170858125991700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133302956936948054935849 : Int) * (133302956936948054935849 : Int) * (11311448266845953558512856091779170858125991700625 : Int) = (17769678328133827560669781787358715651505350801 : Int) * 3363249658714909251914025 * 3363249658714909251914025 := rfl
  have hBridge15 : (q11EdgeS001G019082P08LogP1 * (q11EdgeS001G019082P08LogY ^ 2)) = N3.frac (17769678328133827560669781787358715651505350801) (11311448266845953558512856091779170858125991700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11311448266845953558512856091779170858125991700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11311448266845953558512856091779170858125991700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17769678328133827560669781787358715651505350801 : Int) * 11311448266845953558512856091779170858125991700625 = (17769678328133827560669781787358715651505350801 : Int) * 11311448266845953558512856091779170858125991700625 := rfl
  have hBridge19 : (q11EdgeS001G019082P08LogP1 * (q11EdgeS001G019082P08LogY ^ 2)) = q11EdgeS001G019082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 1 q11EdgeS001G019082P08LogP1 q11EdgeS001G019082P08LogP2 q11EdgeS001G019082P08LogP1_exact hBridge19
theorem q11EdgeS001G019082P08LogP3_exact : (q11EdgeS001G019082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P08LogP3 := by
  have hBridge1 : q11EdgeS001G019082P08LogP3 = N3.frac (2368750664958642723812250130376713599804774157125415043329922295765049) (38043224523041005062867281532280596323880155692910206270174644546038765625) := rfl
  have hBridge2 : q11EdgeS001G019082P08LogP2 = N3.frac (17769678328133827560669781787358715651505350801) (11311448266845953558512856091779170858125991700625) := rfl
  have hBridge3 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt4 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge8 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge10 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge9.trans hBridge8
  have hInt11 : (11311448266845953558512856091779170858125991700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38043224523041005062867281532280596323880155692910206270174644546038765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17769678328133827560669781787358715651505350801 : Int) * (133302956936948054935849 : Int) * (38043224523041005062867281532280596323880155692910206270174644546038765625 : Int) = (2368750664958642723812250130376713599804774157125415043329922295765049 : Int) * 11311448266845953558512856091779170858125991700625 * 3363249658714909251914025 := rfl
  have hBridge15 : (q11EdgeS001G019082P08LogP2 * (q11EdgeS001G019082P08LogY ^ 2)) = N3.frac (2368750664958642723812250130376713599804774157125415043329922295765049) (38043224523041005062867281532280596323880155692910206270174644546038765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38043224523041005062867281532280596323880155692910206270174644546038765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38043224523041005062867281532280596323880155692910206270174644546038765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2368750664958642723812250130376713599804774157125415043329922295765049 : Int) * 38043224523041005062867281532280596323880155692910206270174644546038765625 = (2368750664958642723812250130376713599804774157125415043329922295765049 : Int) * 38043224523041005062867281532280596323880155692910206270174644546038765625 := rfl
  have hBridge19 : (q11EdgeS001G019082P08LogP2 * (q11EdgeS001G019082P08LogY ^ 2)) = q11EdgeS001G019082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 2 q11EdgeS001G019082P08LogP2 q11EdgeS001G019082P08LogP3 q11EdgeS001G019082P08LogP2_exact hBridge19
theorem q11EdgeS001G019082P08LogP4_exact : (q11EdgeS001G019082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P08LogP4 := by
  have hBridge1 : q11EdgeS001G019082P08LogP4 = N3.frac (315761467885349020993063762998629371874055984572561260094592674237746231058383552334071341601) (127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625) := rfl
  have hBridge2 : q11EdgeS001G019082P08LogP3 = N3.frac (2368750664958642723812250130376713599804774157125415043329922295765049) (38043224523041005062867281532280596323880155692910206270174644546038765625) := rfl
  have hBridge3 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt4 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge8 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge10 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge9.trans hBridge8
  have hInt11 : (38043224523041005062867281532280596323880155692910206270174644546038765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2368750664958642723812250130376713599804774157125415043329922295765049 : Int) * (133302956936948054935849 : Int) * (127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625 : Int) = (315761467885349020993063762998629371874055984572561260094592674237746231058383552334071341601 : Int) * 38043224523041005062867281532280596323880155692910206270174644546038765625 * 3363249658714909251914025 := rfl
  have hBridge15 : (q11EdgeS001G019082P08LogP3 * (q11EdgeS001G019082P08LogY ^ 2)) = N3.frac (315761467885349020993063762998629371874055984572561260094592674237746231058383552334071341601) (127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315761467885349020993063762998629371874055984572561260094592674237746231058383552334071341601 : Int) * 127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625 = (315761467885349020993063762998629371874055984572561260094592674237746231058383552334071341601 : Int) * 127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625 := rfl
  have hBridge19 : (q11EdgeS001G019082P08LogP3 * (q11EdgeS001G019082P08LogY ^ 2)) = q11EdgeS001G019082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 3 q11EdgeS001G019082P08LogP3 q11EdgeS001G019082P08LogP4 q11EdgeS001G019082P08LogP3_exact hBridge19
theorem q11EdgeS001G019082P08LogP5_exact : (q11EdgeS001G019082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P08LogP5 := by
  have hBridge1 : q11EdgeS001G019082P08LogP5 = N3.frac (42091937355868186748947769393492955406055646636156199332972756639499964125918260236619811685071563034514525419954249) (430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625) := rfl
  have hBridge2 : q11EdgeS001G019082P08LogP4 = N3.frac (315761467885349020993063762998629371874055984572561260094592674237746231058383552334071341601) (127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625) := rfl
  have hBridge3 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt4 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge8 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge10 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge9.trans hBridge8
  have hInt11 : (127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (315761467885349020993063762998629371874055984572561260094592674237746231058383552334071341601 : Int) * (133302956936948054935849 : Int) * (430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625 : Int) = (42091937355868186748947769393492955406055646636156199332972756639499964125918260236619811685071563034514525419954249 : Int) * 127948861893532326581829188579286642351562111309448291837990709751814753800719594681126379625390625 * 3363249658714909251914025 := rfl
  have hBridge15 : (q11EdgeS001G019082P08LogP4 * (q11EdgeS001G019082P08LogY ^ 2)) = N3.frac (42091937355868186748947769393492955406055646636156199332972756639499964125918260236619811685071563034514525419954249) (430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42091937355868186748947769393492955406055646636156199332972756639499964125918260236619811685071563034514525419954249 : Int) * 430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625 = (42091937355868186748947769393492955406055646636156199332972756639499964125918260236619811685071563034514525419954249 : Int) * 430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625 := rfl
  have hBridge19 : (q11EdgeS001G019082P08LogP4 * (q11EdgeS001G019082P08LogY ^ 2)) = q11EdgeS001G019082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 4 q11EdgeS001G019082P08LogP4 q11EdgeS001G019082P08LogP5 q11EdgeS001G019082P08LogP4_exact hBridge19
theorem q11EdgeS001G019082P08LogP6_exact : (q11EdgeS001G019082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P08LogP6 := by
  have hBridge1 : q11EdgeS001G019082P08LogP6 = N3.frac (5610979712742012074057068087246023902493403866634684604070464581379036937837152553087007164826370444395792245006299397707094469320209972401) (1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625) := rfl
  have hBridge2 : q11EdgeS001G019082P08LogP5 = N3.frac (42091937355868186748947769393492955406055646636156199332972756639499964125918260236619811685071563034514525419954249) (430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625) := rfl
  have hBridge3 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hInt4 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge8 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge10 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge9.trans hBridge8
  have hInt11 : (430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42091937355868186748947769393492955406055646636156199332972756639499964125918260236619811685071563034514525419954249 : Int) * (133302956936948054935849 : Int) * (1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625 : Int) = (5610979712742012074057068087246023902493403866634684604070464581379036937837152553087007164826370444395792245006299397707094469320209972401 : Int) * 430323966096383654927837423336842085993971578316302520644409312310714062200472116976521244367083559070402461438269541015625 * 3363249658714909251914025 := rfl
  have hBridge15 : (q11EdgeS001G019082P08LogP5 * (q11EdgeS001G019082P08LogY ^ 2)) = N3.frac (5610979712742012074057068087246023902493403866634684604070464581379036937837152553087007164826370444395792245006299397707094469320209972401) (1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5610979712742012074057068087246023902493403866634684604070464581379036937837152553087007164826370444395792245006299397707094469320209972401 : Int) * 1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625 = (5610979712742012074057068087246023902493403866634684604070464581379036937837152553087007164826370444395792245006299397707094469320209972401 : Int) * 1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625 := rfl
  have hBridge19 : (q11EdgeS001G019082P08LogP5 * (q11EdgeS001G019082P08LogY ^ 2)) = q11EdgeS001G019082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08LogY ^ 2) 5 q11EdgeS001G019082P08LogP5 q11EdgeS001G019082P08LogP6 q11EdgeS001G019082P08LogP5_exact hBridge19
def q11EdgeS001G019082P08LogPositive : QI := ⟨((318403439353 : Rat) / 1099511627776), ((159201721445 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082P08LogPositive_exact : logPos q11EdgeS001G019082P08LogArgument q11EdgeS001G019082P08LogK = q11EdgeS001G019082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082P08LogArgument q11EdgeS001G019082P08LogK q11EdgeS001G019082P08LogDown q11EdgeS001G019082P08LogUp q11EdgeS001G019082P08LogY q11EdgeS001G019082P08LogH0 q11EdgeS001G019082P08LogP6 q11EdgeS001G019082P08LogPositive
    q11EdgeS001G019082P08LogDown_exact q11EdgeS001G019082P08LogUp_exact q11EdgeS001G019082P08LogY_exact q11EdgeS001G019082P08LogH0_exact q11EdgeS001G019082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P08LogDown = N3.frac (734404853069) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082P08LogUp = N3.frac (367202426535) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G019082P08LogY = N3.frac (-365106774707) (1833916480845) := rfl
  have hBridge7 : q11EdgeS001G019082P08LogH0 = N3.frac (11194476609994437287115553061236404160312112634529510524360777280926641660842019936285619253966031024660052247799016996614356) (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375) := rfl
  have hBridge8 : q11EdgeS001G019082P08LogP6 = N3.frac (5610979712742012074057068087246023902493403866634684604070464581379036937837152553087007164826370444395792245006299397707094469320209972401) (1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734404853069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734404853068 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833916480845 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833916480844 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365106774707 : Int) * 1 < (0 : Int) * 1833916480845 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365106774706 rfl
  have hBridge16 : q11EdgeS001G019082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G019082P08LogY) = N3.frac (365106774707) (1833916480845) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365106774707) (1833916480845))
  have hInt18 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365106774707 : Int) * (11194476609994437287115553061236404160312112634529510524360777280926641660842019936285619253966031024660052247799016996614356 : Int) * (20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875 : Int) = (-4087179249608020119110138505404543988625872018458374227960775745894687405059167676796236083361757105551530057300004635198941457853893692 : Int) * 1833916480845 * 11044981796473847143147827198978946873845270510118431363206505682641660929812117669064045272088478016140329843582251552734375 := rfl
  have hBridge22 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogH0) = N3.frac (-4087179249608020119110138505404543988625872018458374227960775745894687405059167676796236083361757105551530057300004635198941457853893692) (20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4087179249608020119110138505404543988625872018458374227960775745894687405059167676796236083361757105551530057300004635198941457853893692 : Int) * (20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875 : Int) = (-8174358499216040238220277010809087977251744036916748455921551491789374810118335353592472166723514211103060114600009270397882915707787384 : Int) * 1 * 20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogH0)) = N3.frac (-8174358499216040238220277010809087977251744036916748455921551491789374810118335353592472166723514211103060114600009270397882915707787384) (20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2654203357309060190086014444878700358025719736173456838075557094015262071618959958220260042115618881472906879080621962884619397022256920954495458671885986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365106774707 : Int) * (5610979712742012074057068087246023902493403866634684604070464581379036937837152553087007164826370444395792245006299397707094469320209972401 : Int) * (2654203357309060190086014444878700358025719736173456838075557094015262071618959958220260042115618881472906879080621962884619397022256920954495458671885986328125 : Int) = (2048606705865645379536627757591093469049196141088952466010356607066379106635540421054327782297156448614537989936292699994433932785659625835346594861507 : Int) * 1833916480845 * 1447286932110508507155481124381585146082159798102709567601883107234889369665012466027528422844183920616478383006677451987332024025958565273681640625 := rfl
  have hBridge32 : ((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) = N3.frac (2048606705865645379536627757591093469049196141088952466010356607066379106635540421054327782297156448614537989936292699994433932785659625835346594861507) (2654203357309060190086014444878700358025719736173456838075557094015262071618959958220260042115618881472906879080621962884619397022256920954495458671885986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833916480845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365106774707 : Int) * (-365106774707 : Int) * (3363249658714909251914025 : Int) = (133302956936948054935849 : Int) * 1833916480845 * 1833916480845 := rfl
  have hBridge37 : (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) = N3.frac (133302956936948054935849) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G019082P08LogY ^ 2) = (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogY) := pow_two q11EdgeS001G019082P08LogY
  have hBridge39 : (q11EdgeS001G019082P08LogY ^ 2) = N3.frac (133302956936948054935849) (3363249658714909251914025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3363249658714909251914025 - (133302956936948054935849 : Int) * 1) * (3363249658714909251914025 : Int) = (3229946701777961196978176 : Int) * 1 * 3363249658714909251914025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2)) = N3.frac (3229946701777961196978176) (3363249658714909251914025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2654203357309060190086014444878700358025719736173456838075557094015262071618959958220260042115618881472906879080621962884619397022256920954495458671885986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3363249658714909251914025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2549003567895727170368715502955449983587018381366328894885908935255048784617580111403169882578706613390720954852791399230964682619772068894985735372800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3229946701777961196978176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2048606705865645379536627757591093469049196141088952466010356607066379106635540421054327782297156448614537989936292699994433932785659625835346594861507 : Int) * 3363249658714909251914025 * (2549003567895727170368715502955449983587018381366328894885908935255048784617580111403169882578706613390720954852791399230964682619772068894985735372800000000000 : Int) = (2048606705865645379536627757591093469049196141088952466010356607066379106635540421054327782297156448614537989936292699994433932785659625835346594861507 : Int) * 2654203357309060190086014444878700358025719736173456838075557094015262071618959958220260042115618881472906879080621962884619397022256920954495458671885986328125 * (3229946701777961196978176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) / ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2))) = N3.frac (2048606705865645379536627757591093469049196141088952466010356607066379106635540421054327782297156448614537989936292699994433932785659625835346594861507) (2549003567895727170368715502955449983587018381366328894885908935255048784617580111403169882578706613390720954852791399230964682619772068894985735372800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2549003567895727170368715502955449983587018381366328894885908935255048784617580111403169882578706613390720954852791399230964682619772068894985735372800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1274501783947863585184357751477724991793509190683164447442954467627524392308790055701584941289353306695360477426395699615482341309886034447492867686400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2048606705865645379536627757591093469049196141088952466010356607066379106635540421054327782297156448614537989936292699994433932785659625835346594861507 : Int) * (1274501783947863585184357751477724991793509190683164447442954467627524392308790055701584941289353306695360477426395699615482341309886034447492867686400000000000 : Int) = (2048606705865645379536627757591093469049196141088952466010356607066379106635540421054327782297156448614537989936292699994433932785659625835346594861507 : Int) * 1 * 2549003567895727170368715502955449983587018381366328894885908935255048784617580111403169882578706613390720954852791399230964682619772068894985735372800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) / ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2)))) = N3.frac (2048606705865645379536627757591093469049196141088952466010356607066379106635540421054327782297156448614537989936292699994433932785659625835346594861507) (1274501783947863585184357751477724991793509190683164447442954467627524392308790055701584941289353306695360477426395699615482341309886034447492867686400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G019082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G019082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G019082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G019082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367202426535 : Int) * 1099511627776 - (734404853069 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G019082P08LogUp - q11EdgeS001G019082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734404853069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734404853069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734404853069 : Int) = (1 : Int) * 1099511627776 * (734404853069 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G019082P08LogUp - q11EdgeS001G019082P08LogDown) / q11EdgeS001G019082P08LogDown) = N3.frac (1) (734404853069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1274501783947863585184357751477724991793509190683164447442954467627524392308790055701584941289353306695360477426395699615482341309886034447492867686400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19627327472797099211839109372756964873620041536520732490621498801463875641555366857804408095856040923108551352366493774078428056172244930491390162370560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8174358499216040238220277010809087977251744036916748455921551491789374810118335353592472166723514211103060114600009270397882915707787384 : Int) * 1274501783947863585184357751477724991793509190683164447442954467627524392308790055701584941289353306695360477426395699615482341309886034447492867686400000000000 - (2048606705865645379536627757591093469049196141088952466010356607066379106635540421054327782297156448614537989936292699994433932785659625835346594861507 : Int) * 20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875) * (19627327472797099211839109372756964873620041536520732490621498801463875641555366857804408095856040923108551352366493774078428056172244930491390162370560000000000 : Int) = (-7920822713656591463221441305206490280038259741651476146409612850147995920764773578492973646481187462836875256455881617158445405487312164303039386682057129706683 : Int) * 20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875 * 1274501783947863585184357751477724991793509190683164447442954467627524392308790055701584941289353306695360477426395699615482341309886034447492867686400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) / ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2))))) = N3.frac (-7920822713656591463221441305206490280038259741651476146409612850147995920764773578492973646481187462836875256455881617158445405487312164303039386682057129706683) (19627327472797099211839109372756964873620041536520732490621498801463875641555366857804408095856040923108551352366493774078428056172244930491390162370560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G019082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19627327472797099211839109372756964873620041536520732490621498801463875641555366857804408095856040923108551352366493774078428056172244930491390162370560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7920822713656591463221441305206490280038259741651476146409612850147995920764773578492973646481187462836875256455881617158445405487312164303039386682057129706683 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 19627327472797099211839109372756964873620041536520732490621498801463875641555366857804408095856040923108551352366493774078428056172244930491390162370560000000000) * (958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000 : Int) = (277529491505833716915489079046136019278351168328696828616140095290850075638086146070231547610392252025442606323279880923391809179253442161850842914860828693221195772049 : Int) * 19627327472797099211839109372756964873620041536520732490621498801463875641555366857804408095856040923108551352366493774078428056172244930491390162370560000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) / ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2))))) + ((q11EdgeS001G019082P08LogK : Rat) * L2.lo)) = N3.frac (277529491505833716915489079046136019278351168328696828616140095290850075638086146070231547610392252025442606323279880923391809179253442161850842914860828693221195772049) (958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1274501783947863585184357751477724991793509190683164447442954467627524392308790055701584941289353306695360477426395699615482341309886034447492867686400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8174358499216040238220277010809087977251744036916748455921551491789374810118335353592472166723514211103060114600009270397882915707787384 : Int) * 1274501783947863585184357751477724991793509190683164447442954467627524392308790055701584941289353306695360477426395699615482341309886034447492867686400000000000 + (2048606705865645379536627757591093469049196141088952466010356607066379106635540421054327782297156448614537989936292699994433932785659625835346594861507 : Int) * 20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875) * (98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000 : Int) = (-39604113252797524612797818077391776731162904474681175004349384485145062115601485470591643390039458840422283195640557635603151228293735172523614554766910039861337 : Int) * 20255574147186403782840120212359643828126532666963451609783350916519689215586769382686978230308262106832220816419892075892161937060546875 * 1274501783947863585184357751477724991793509190683164447442954467627524392308790055701584941289353306695360477426395699615482341309886034447492867686400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) / ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2))))) = N3.frac (-39604113252797524612797818077391776731162904474681175004349384485145062115601485470591643390039458840422283195640557635603151228293735172523614554766910039861337) (98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734404853069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39604113252797524612797818077391776731162904474681175004349384485145062115601485470591643390039458840422283195640557635603151228293735172523614554766910039861337 : Int) * 734404853069 + (1 : Int) * 98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000) * (98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000 : Int) = (-39604113252663897176985155762389179863616598050004805028918497546073628317203927160722542741669895171782173717116489109678429785063312564330471167835710039861337 : Int) * 98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000 * 734404853069 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) / ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2))))) + ((q11EdgeS001G019082P08LogUp - q11EdgeS001G019082P08LogDown) / q11EdgeS001G019082P08LogDown)) = N3.frac (-39604113252663897176985155762389179863616598050004805028918497546073628317203927160722542741669895171782173717116489109678429785063312564330471167835710039861337) (98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G019082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39604113252663897176985155762389179863616598050004805028918497546073628317203927160722542741669895171782173717116489109678429785063312564330471167835710039861337 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000) * (958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000 : Int) = (277529494588051101087561221634097513737666560956786286892484498731757838812627632649817923283671734219692846612754482297701770108306964877232853714230329018656107401071 : Int) * 98136637363985496059195546863784824368100207682603662453107494007319378207776834289022040479280204615542756761832468870392140280861224652456950811852800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) / ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2))))) + ((q11EdgeS001G019082P08LogUp - q11EdgeS001G019082P08LogDown) / q11EdgeS001G019082P08LogDown)) + ((q11EdgeS001G019082P08LogK : Rat) * L2.hi)) = N3.frac (277529494588051101087561221634097513737666560956786286892484498731757838812627632649817923283671734219692846612754482297701770108306964877232853714230329018656107401071) (958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318403439353 : Int) * 958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000 ≤ (277529491505833716915489079046136019278351168328696828616140095290850075638086146070231547610392252025442606323279880923391809179253442161850842914860828693221195772049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183490008627437388828492903886303825903625188450320450344051467339770624817449418759660076415344434098459553402124010578939644223340692772662602967923900150765032833024 rfl
  have hInt115 : (277529491505833716915489079046136019278351168328696828616140095290850075638086146070231547610392252025442606323279880923391809179253442161850842914860828693221195772049 : Int) * 1099511627776 < ((318403439353 : Int)+1) * 958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 774875590630233471124588608455344849566103402200105940799576403825457677992871228594070787640126314100200180600146193233483600706944704223987307304076099849234967166975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) / ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2))))) + ((q11EdgeS001G019082P08LogK : Rat) * L2.lo))) = N3.frac (318403439353) 1099511627776 := root129_rdn_cert (318403439353 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318403442890 : Int)-1) * 958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000 < (277529494588051101087561221634097513737666560956786286892484498731757838812627632649817923283671734219692846612754482297701770108306964877232853714230329018656107401071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336584264023056170525781298388059720026519498912071628576049142207710999087514865287096191853268732196996518250955139724945582550843160301350138482625320515456095748095 rfl
  have hInt119 : (277529494588051101087561221634097513737666560956786286892484498731757838812627632649817923283671734219692846612754482297701770108306964877232853714230329018656107401071 : Int) * 1099511627776 ≤ (318403442890 : Int) * 958365599257670859953081512341648675469728590650426391143627871165228302810320647353730864055470748198659734002270203812423244930285396996649910272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 621781335234614689427300213953588955443209091738354762567578728957517303722805782066634672202202016001663215751315064087477662379442236695299771789374679484543904251904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) / ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2))))) + ((q11EdgeS001G019082P08LogUp - q11EdgeS001G019082P08LogDown) / q11EdgeS001G019082P08LogDown)) + ((q11EdgeS001G019082P08LogK : Rat) * L2.hi))) = N3.frac (318403442890) 1099511627776 := root129_rup_cert (318403442890 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G019082P08LogPositive.lo = N3.frac (318403439353) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G019082P08LogPositive.hi = N3.frac (159201721445) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318403439353 : Int) * 1099511627776 = (318403439353 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) / ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2))))) + ((q11EdgeS001G019082P08LogK : Rat) * L2.lo))) = q11EdgeS001G019082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318403442890 : Int) * 549755813888 = (159201721445 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G019082P08LogY * q11EdgeS001G019082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P08LogY) * q11EdgeS001G019082P08LogP6) / ((1 : Rat) - (q11EdgeS001G019082P08LogY ^ 2))))) + ((q11EdgeS001G019082P08LogUp - q11EdgeS001G019082P08LogDown) / q11EdgeS001G019082P08LogDown)) + ((q11EdgeS001G019082P08LogK : Rat) * L2.hi))) = q11EdgeS001G019082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G019082P08LogValue : QI := ⟨((318403439353 : Rat) / 1099511627776), ((159201721445 : Rat) / 549755813888)⟩
theorem q11EdgeS001G019082P08LogValue_exact : logI q11EdgeS001G019082P08LogArgument = q11EdgeS001G019082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082P08LogArgument q11EdgeS001G019082P08LogK q11EdgeS001G019082P08LogPositive q11EdgeS001G019082P08LogValue q11EdgeS001G019082P08LogK_exact q11EdgeS001G019082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P08LogArgument = N3.frac (131001218478406411186539098821257988600961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (131001218478406411186539098821257988600961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131001218478406411186539098821257988600960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P08LogPositive.lo = N3.frac (318403439353) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G019082P08LogPositive.hi = N3.frac (159201721445) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G019082P08LogValue.lo = N3.frac (318403439353) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G019082P08LogValue.hi = N3.frac (159201721445) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318403439353 : Int) * 1099511627776 = (318403439353 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G019082P08LogPositive.lo = q11EdgeS001G019082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159201721445 : Int) * 549755813888 = (159201721445 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G019082P08LogPositive.hi = q11EdgeS001G019082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082P08AtanMagnitude : Rat := ((51494635568055559817 : Rat) / 4668700287500000000)
def q11EdgeS001G019082P08AtanReduced : Rat := ((4668700287500000000 : Rat) / 51494635568055559817)
def q11EdgeS001G019082P08AtanRatio : Rat := ((4668700287500000000 : Rat) / 51494635568055559817)
def q11EdgeS001G019082P08AtanDown : Rat := ((6230370159 : Rat) / 68719476736)
def q11EdgeS001G019082P08AtanUp : Rat := ((99685922545 : Rat) / 1099511627776)
def q11EdgeS001G019082P08AtanIndex : Nat := 0
theorem q11EdgeS001G019082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082P08AtanArgument = q11EdgeS001G019082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082P08AtanArgument = N3.frac (51494635568055559817) (4668700287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4668700287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668700287499999999 rfl
  have hInt5 : (0 : Int) * 4668700287500000000 ≤ (51494635568055559817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51494635568055559817 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082P08AtanMagnitude = N3.frac (51494635568055559817) (4668700287500000000) := rfl
  have hInt8 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (51494635568055559817 : Int) * 4668700287500000000 = (51494635568055559817 : Int) * 4668700287500000000 := rfl
  have hBridge11 : q11EdgeS001G019082P08AtanArgument = q11EdgeS001G019082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082P08AtanMagnitude = q11EdgeS001G019082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G019082P08AtanMagnitude = N3.frac (51494635568055559817) (4668700287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4668700287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668700287499999999 rfl
  have hInt5 : (1 : Int) * 4668700287500000000 < (51494635568055559817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46825935280555559816 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4668700287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51494635568055559817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (51494635568055559817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4668700287500000000 * (51494635568055559817 : Int) = (4668700287500000000 : Int) * 1 * (51494635568055559817 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082P08AtanMagnitude) = N3.frac (4668700287500000000) (51494635568055559817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082P08AtanReduced = N3.frac (4668700287500000000) (51494635568055559817) := rfl
  have hInt14 : (51494635568055559817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (51494635568055559817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4668700287500000000 : Int) * 51494635568055559817 = (4668700287500000000 : Int) * 51494635568055559817 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082P08AtanMagnitude) = q11EdgeS001G019082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082P08AtanIndex_exact : atIdx q11EdgeS001G019082P08AtanReduced = q11EdgeS001G019082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G019082P08AtanReduced = N3.frac (4668700287500000000) (51494635568055559817) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (51494635568055559817 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51494635568055559816 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4668700287500000000 : Int) * 8 < (1 : Int) * 51494635568055559817 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14145033268055559816 rfl
  have hBridge13 : q11EdgeS001G019082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082P08AtanIndex]
theorem q11EdgeS001G019082P08AtanRatio_exact : (q11EdgeS001G019082P08AtanReduced - (q11EdgeS001G019082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082P08AtanReduced * ((q11EdgeS001G019082P08AtanIndex : Rat) / 4)) = q11EdgeS001G019082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G019082P08AtanReduced = N3.frac (4668700287500000000) (51494635568055559817) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (51494635568055559817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51494635568055559817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4668700287500000000 : Int) * 1 - (0 : Int) * 51494635568055559817) * (51494635568055559817 : Int) = (4668700287500000000 : Int) * 51494635568055559817 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082P08AtanReduced - ((q11EdgeS001G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (4668700287500000000) (51494635568055559817) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (51494635568055559817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4668700287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 51494635568055559817 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082P08AtanReduced * ((q11EdgeS001G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082P08AtanReduced * ((q11EdgeS001G019082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (51494635568055559817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51494635568055559817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4668700287500000000 : Int) * 1 * (51494635568055559817 : Int) = (4668700287500000000 : Int) * 51494635568055559817 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P08AtanReduced - ((q11EdgeS001G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P08AtanReduced * ((q11EdgeS001G019082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4668700287500000000) (51494635568055559817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082P08AtanRatio = N3.frac (4668700287500000000) (51494635568055559817) := rfl
  have hInt35 : (51494635568055559817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51494635568055559817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4668700287500000000 : Int) * 51494635568055559817 = (4668700287500000000 : Int) * 51494635568055559817 := rfl
  have hBridge38 : ((q11EdgeS001G019082P08AtanReduced - ((q11EdgeS001G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P08AtanReduced * ((q11EdgeS001G019082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082P08AtanDown_exact : rdn q11EdgeS001G019082P08AtanRatio = q11EdgeS001G019082P08AtanDown := by
  have hBridge1 : q11EdgeS001G019082P08AtanRatio = N3.frac (4668700287500000000) (51494635568055559817) := rfl
  have hInt2 : 0 < (51494635568055559817 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99685922544 : Int) * 51494635568055559817 ≤ (4668700287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38710208993979185552 rfl
  have hInt4 : (4668700287500000000 : Int) * 1099511627776 < ((99685922544 : Int)+1) * 51494635568055559817 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12784426574076374264 rfl
  have hBridge5 : (rdn q11EdgeS001G019082P08AtanRatio) = N3.frac (99685922544) 1099511627776 := root129_rdn_cert (99685922544 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99685922544 : Int) * 68719476736 = (6230370159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082P08AtanRatio) = q11EdgeS001G019082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082P08AtanUp_exact : rup q11EdgeS001G019082P08AtanRatio = q11EdgeS001G019082P08AtanUp := by
  have hBridge1 : q11EdgeS001G019082P08AtanRatio = N3.frac (4668700287500000000) (51494635568055559817) := rfl
  have hInt2 : 0 < (51494635568055559817 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99685922545 : Int)-1) * 51494635568055559817 < (4668700287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38710208993979185551 rfl
  have hInt4 : (4668700287500000000 : Int) * 1099511627776 ≤ (99685922545 : Int) * 51494635568055559817 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12784426574076374265 rfl
  have hBridge5 : (rup q11EdgeS001G019082P08AtanRatio) = N3.frac (99685922545) 1099511627776 := root129_rup_cert (99685922545 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P08AtanUp = N3.frac (99685922545) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99685922545 : Int) * 1099511627776 = (99685922545 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082P08AtanRatio) = q11EdgeS001G019082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082P08AtanH0 : Rat := ((901723585928314527287989549394531644705279146477425548125826480732228522888227785932299321841765465799832540157 : Rat) / (385 * 2 ^ 360))
def q11EdgeS001G019082P08AtanH1 : Rat := ((190530636229725649351655807942865123951118825476544910597069936115714907417018259474502889 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS001G019082P08AtanH2 : Rat := ((8061737533543250780911471995734216719273824040660236970188787678397 : Rat) / (385 * 2 ^ 216))
def q11EdgeS001G019082P08AtanH3 : Rat := ((243750421448428974307854903270492419382098375 : Rat) / (77 * 2 ^ 144))
def q11EdgeS001G019082P08AtanH4 : Rat := ((51596673700702678183127 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G019082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P08AtanP1 : Rat := ((38817512318157685281 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G019082P08AtanP2 : Rat := ((1506799262570323633799194447363844048961 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G019082P08AtanP3 : Rat := ((58490198935814454061375745863479786072380820059698593043041 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G019082P08AtanP4 : Rat := ((2270444017682471105344837946234593767941714719958934886765637131098334565179521 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G019082P08AtanP5 : Rat := ((88132988624076747547325352040695846678255009458266613498423615471608125525302505023382023584330401 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G019082P08AtanP6 : Rat := ((3421103371551150294372235486095963524659564260410464334159288195873661112709996684216729176619127758558623284478527681 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G019082P08AtanH6_exact : hsum (-q11EdgeS001G019082P08AtanDown ^ 2) 6 0 = q11EdgeS001G019082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge8 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (-38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082P08AtanH5_exact : hsum (-q11EdgeS001G019082P08AtanDown ^ 2) 5 1 = q11EdgeS001G019082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge8 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (-38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38817512318157685281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH6)) = q11EdgeS001G019082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P08AtanDown ^ 2) 5 0 q11EdgeS001G019082P08AtanH6 q11EdgeS001G019082P08AtanH5 q11EdgeS001G019082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_adf58a32190a7c1e : q11EdgeS001G019082P08AtanH4 = N3.frac (51596673700702678183127) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanH4_exact : hsum (-q11EdgeS001G019082P08AtanDown ^ 2) 4 2 = q11EdgeS001G019082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge8 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (-38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P08AtanH4 = N3.frac (51596673700702678183127) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_adf58a32190a7c1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38817512318157685281 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-38817512318157685281 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH5) = N3.frac (-38817512318157685281) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-38817512318157685281 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51596673700702678183127 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH5)) = N3.frac (51596673700702678183127) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51596673700702678183127 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51596673700702678183127 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH5)) = q11EdgeS001G019082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P08AtanDown ^ 2) 4 1 q11EdgeS001G019082P08AtanH5 q11EdgeS001G019082P08AtanH4 q11EdgeS001G019082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d641defbbf7bd15 : q11EdgeS001G019082P08AtanH3 = N3.frac (243750421448428974307854903270492419382098375) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanH3_exact : hsum (-q11EdgeS001G019082P08AtanDown ^ 2) 3 3 = q11EdgeS001G019082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge8 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (-38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P08AtanH3 = N3.frac (243750421448428974307854903270492419382098375) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6d641defbbf7bd15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P08AtanH4 = N3.frac (51596673700702678183127) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_adf58a32190a7c1e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38817512318157685281 : Int) * (51596673700702678183127 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-222539390772554321291142532662793883383743 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH4) = N3.frac (-222539390772554321291142532662793883383743) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-222539390772554321291142532662793883383743 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (243750421448428974307854903270492419382098375 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH4)) = N3.frac (243750421448428974307854903270492419382098375) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (243750421448428974307854903270492419382098375 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (243750421448428974307854903270492419382098375 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH4)) = q11EdgeS001G019082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P08AtanDown ^ 2) 3 2 q11EdgeS001G019082P08AtanH4 q11EdgeS001G019082P08AtanH3 q11EdgeS001G019082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b506f383197bdb5c : q11EdgeS001G019082P08AtanH2 = N3.frac (8061737533543250780911471995734216719273824040660236970188787678397) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanH2_exact : hsum (-q11EdgeS001G019082P08AtanDown ^ 2) 2 4 = q11EdgeS001G019082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge8 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (-38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P08AtanH2 = N3.frac (8061737533543250780911471995734216719273824040660236970188787678397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b506f383197bdb5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P08AtanH3 = N3.frac (243750421448428974307854903270492419382098375) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6d641defbbf7bd15
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-38817512318157685281 : Int) * (243750421448428974307854903270492419382098375 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-9461784987130518965643227181681313856219661036408919278631518375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH3) = N3.frac (-9461784987130518965643227181681313856219661036408919278631518375) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-9461784987130518965643227181681313856219661036408919278631518375 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8061737533543250780911471995734216719273824040660236970188787678397 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH3)) = N3.frac (8061737533543250780911471995734216719273824040660236970188787678397) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8061737533543250780911471995734216719273824040660236970188787678397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8061737533543250780911471995734216719273824040660236970188787678397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH3)) = q11EdgeS001G019082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P08AtanDown ^ 2) 2 3 q11EdgeS001G019082P08AtanH3 q11EdgeS001G019082P08AtanH2 q11EdgeS001G019082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3baa8ce2be489c1b : q11EdgeS001G019082P08AtanH1 = N3.frac (190530636229725649351655807942865123951118825476544910597069936115714907417018259474502889) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanH1_exact : hsum (-q11EdgeS001G019082P08AtanDown ^ 2) 1 5 = q11EdgeS001G019082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge8 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (-38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P08AtanH1 = N3.frac (190530636229725649351655807942865123951118825476544910597069936115714907417018259474502889) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_3baa8ce2be489c1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P08AtanH2 = N3.frac (8061737533543250780911471995734216719273824040660236970188787678397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b506f383197bdb5c
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-38817512318157685281 : Int) * (8061737533543250780911471995734216719273824040660236970188787678397 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-312936596014069292722119197886966495852264193477986872502898329383832977602363368574557 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH2) = N3.frac (-312936596014069292722119197886966495852264193477986872502898329383832977602363368574557) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-312936596014069292722119197886966495852264193477986872502898329383832977602363368574557 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (190530636229725649351655807942865123951118825476544910597069936115714907417018259474502889 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH2)) = N3.frac (190530636229725649351655807942865123951118825476544910597069936115714907417018259474502889) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (190530636229725649351655807942865123951118825476544910597069936115714907417018259474502889 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (190530636229725649351655807942865123951118825476544910597069936115714907417018259474502889 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH2)) = q11EdgeS001G019082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P08AtanDown ^ 2) 1 4 q11EdgeS001G019082P08AtanH2 q11EdgeS001G019082P08AtanH1 q11EdgeS001G019082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34b8f9a6f1d6a5d1 : q11EdgeS001G019082P08AtanH0 = N3.frac (901723585928314527287989549394531644705279146477425548125826480732228522888227785932299321841765465799832540157) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanH0_exact : hsum (-q11EdgeS001G019082P08AtanDown ^ 2) 0 6 = q11EdgeS001G019082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge8 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (-38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P08AtanH0 = N3.frac (901723585928314527287989549394531644705279146477425548125826480732228522888227785932299321841765465799832540157) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_34b8f9a6f1d6a5d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P08AtanH1 = N3.frac (190530636229725649351655807942865123951118825476544910597069936115714907417018259474502889) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_3baa8ce2be489c1b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-38817512318157685281 : Int) * (190530636229725649351655807942865123951118825476544910597069936115714907417018259474502889 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-2465308439611265449460480369363110834358634852277602096480543307671951780896464801224792536370484867462425603 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH1) = N3.frac (-2465308439611265449460480369363110834358634852277602096480543307671951780896464801224792536370484867462425603) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-2465308439611265449460480369363110834358634852277602096480543307671951780896464801224792536370484867462425603 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (901723585928314527287989549394531644705279146477425548125826480732228522888227785932299321841765465799832540157 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH1)) = N3.frac (901723585928314527287989549394531644705279146477425548125826480732228522888227785932299321841765465799832540157) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (901723585928314527287989549394531644705279146477425548125826480732228522888227785932299321841765465799832540157 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (901723585928314527287989549394531644705279146477425548125826480732228522888227785932299321841765465799832540157 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P08AtanDown ^ 2)) * q11EdgeS001G019082P08AtanH1)) = q11EdgeS001G019082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P08AtanDown ^ 2) 0 5 q11EdgeS001G019082P08AtanH1 q11EdgeS001G019082P08AtanH0 q11EdgeS001G019082P08AtanH1_exact hBridge33
theorem q11EdgeS001G019082P08AtanP0_exact : (q11EdgeS001G019082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G019082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_90502eca446ea33b : q11EdgeS001G019082P08AtanP1 = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanP1_exact : (q11EdgeS001G019082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G019082P08AtanP1 = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_90502eca446ea33b
  have hBridge2 : q11EdgeS001G019082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge10 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38817512318157685281 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P08AtanP0 * (q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38817512318157685281 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (38817512318157685281 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P08AtanP0 * (q11EdgeS001G019082P08AtanDown ^ 2)) = q11EdgeS001G019082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08AtanDown ^ 2) 0 q11EdgeS001G019082P08AtanP0 q11EdgeS001G019082P08AtanP1 q11EdgeS001G019082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9ed001e933a55705 : q11EdgeS001G019082P08AtanP2 = N3.frac (1506799262570323633799194447363844048961) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanP2_exact : (q11EdgeS001G019082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G019082P08AtanP2 = N3.frac (1506799262570323633799194447363844048961) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9ed001e933a55705
  have hBridge2 : q11EdgeS001G019082P08AtanP1 = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_90502eca446ea33b
  have hBridge3 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge10 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38817512318157685281 : Int) * (38817512318157685281 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1506799262570323633799194447363844048961 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P08AtanP1 * (q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (1506799262570323633799194447363844048961) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1506799262570323633799194447363844048961 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1506799262570323633799194447363844048961 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P08AtanP1 * (q11EdgeS001G019082P08AtanDown ^ 2)) = q11EdgeS001G019082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08AtanDown ^ 2) 1 q11EdgeS001G019082P08AtanP1 q11EdgeS001G019082P08AtanP2 q11EdgeS001G019082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_df6c5fc4daa7a28f : q11EdgeS001G019082P08AtanP3 = N3.frac (58490198935814454061375745863479786072380820059698593043041) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanP3_exact : (q11EdgeS001G019082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G019082P08AtanP3 = N3.frac (58490198935814454061375745863479786072380820059698593043041) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_df6c5fc4daa7a28f
  have hBridge2 : q11EdgeS001G019082P08AtanP2 = N3.frac (1506799262570323633799194447363844048961) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9ed001e933a55705
  have hBridge3 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge10 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1506799262570323633799194447363844048961 : Int) * (38817512318157685281 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (58490198935814454061375745863479786072380820059698593043041 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P08AtanP2 * (q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (58490198935814454061375745863479786072380820059698593043041) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58490198935814454061375745863479786072380820059698593043041 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (58490198935814454061375745863479786072380820059698593043041 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P08AtanP2 * (q11EdgeS001G019082P08AtanDown ^ 2)) = q11EdgeS001G019082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08AtanDown ^ 2) 2 q11EdgeS001G019082P08AtanP2 q11EdgeS001G019082P08AtanP3 q11EdgeS001G019082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f6d42accf89d63c6 : q11EdgeS001G019082P08AtanP4 = N3.frac (2270444017682471105344837946234593767941714719958934886765637131098334565179521) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanP4_exact : (q11EdgeS001G019082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G019082P08AtanP4 = N3.frac (2270444017682471105344837946234593767941714719958934886765637131098334565179521) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f6d42accf89d63c6
  have hBridge2 : q11EdgeS001G019082P08AtanP3 = N3.frac (58490198935814454061375745863479786072380820059698593043041) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_df6c5fc4daa7a28f
  have hBridge3 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge10 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58490198935814454061375745863479786072380820059698593043041 : Int) * (38817512318157685281 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (2270444017682471105344837946234593767941714719958934886765637131098334565179521 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P08AtanP3 * (q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (2270444017682471105344837946234593767941714719958934886765637131098334565179521) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2270444017682471105344837946234593767941714719958934886765637131098334565179521 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (2270444017682471105344837946234593767941714719958934886765637131098334565179521 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P08AtanP3 * (q11EdgeS001G019082P08AtanDown ^ 2)) = q11EdgeS001G019082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08AtanDown ^ 2) 3 q11EdgeS001G019082P08AtanP3 q11EdgeS001G019082P08AtanP4 q11EdgeS001G019082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_384cc5a0a125b276 : q11EdgeS001G019082P08AtanP5 = N3.frac (88132988624076747547325352040695846678255009458266613498423615471608125525302505023382023584330401) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanP5_exact : (q11EdgeS001G019082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G019082P08AtanP5 = N3.frac (88132988624076747547325352040695846678255009458266613498423615471608125525302505023382023584330401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_384cc5a0a125b276
  have hBridge2 : q11EdgeS001G019082P08AtanP4 = N3.frac (2270444017682471105344837946234593767941714719958934886765637131098334565179521) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f6d42accf89d63c6
  have hBridge3 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge10 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2270444017682471105344837946234593767941714719958934886765637131098334565179521 : Int) * (38817512318157685281 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (88132988624076747547325352040695846678255009458266613498423615471608125525302505023382023584330401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P08AtanP4 * (q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (88132988624076747547325352040695846678255009458266613498423615471608125525302505023382023584330401) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88132988624076747547325352040695846678255009458266613498423615471608125525302505023382023584330401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (88132988624076747547325352040695846678255009458266613498423615471608125525302505023382023584330401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P08AtanP4 * (q11EdgeS001G019082P08AtanDown ^ 2)) = q11EdgeS001G019082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08AtanDown ^ 2) 4 q11EdgeS001G019082P08AtanP4 q11EdgeS001G019082P08AtanP5 q11EdgeS001G019082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd9561eaea35fa50 : q11EdgeS001G019082P08AtanP6 = N3.frac (3421103371551150294372235486095963524659564260410464334159288195873661112709996684216729176619127758558623284478527681) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanP6_exact : (q11EdgeS001G019082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G019082P08AtanP6 = N3.frac (3421103371551150294372235486095963524659564260410464334159288195873661112709996684216729176619127758558623284478527681) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_cd9561eaea35fa50
  have hBridge2 : q11EdgeS001G019082P08AtanP5 = N3.frac (88132988624076747547325352040695846678255009458266613498423615471608125525302505023382023584330401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_384cc5a0a125b276
  have hBridge3 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6230370159 : Int) * (6230370159 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (38817512318157685281 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P08AtanDown ^ 2) = (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanDown) := pow_two q11EdgeS001G019082P08AtanDown
  have hBridge10 : (q11EdgeS001G019082P08AtanDown ^ 2) = N3.frac (38817512318157685281) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88132988624076747547325352040695846678255009458266613498423615471608125525302505023382023584330401 : Int) * (38817512318157685281 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (3421103371551150294372235486095963524659564260410464334159288195873661112709996684216729176619127758558623284478527681 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P08AtanP5 * (q11EdgeS001G019082P08AtanDown ^ 2)) = N3.frac (3421103371551150294372235486095963524659564260410464334159288195873661112709996684216729176619127758558623284478527681) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3421103371551150294372235486095963524659564260410464334159288195873661112709996684216729176619127758558623284478527681 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (3421103371551150294372235486095963524659564260410464334159288195873661112709996684216729176619127758558623284478527681 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P08AtanP5 * (q11EdgeS001G019082P08AtanDown ^ 2)) = q11EdgeS001G019082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P08AtanDown ^ 2) 5 q11EdgeS001G019082P08AtanP5 q11EdgeS001G019082P08AtanP6 q11EdgeS001G019082P08AtanP5_exact hBridge19
def q11EdgeS001G019082P08AtanSeries : QI := ⟨((26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293 : Rat) / (385 * 2 ^ 468)), ((26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763 : Rat) / (385 * 2 ^ 468))⟩
def q11EdgeS001G019082P08AtanShifted : QI := ⟨((26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293 : Rat) / (385 * 2 ^ 468)), ((26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763 : Rat) / (385 * 2 ^ 468))⟩
def q11EdgeS001G019082P08AtanPositive : QI := ⟨((8285179192648932984817268475319890525464295279925505875156280619946885113745925299599455520586392428125909704574719910193804825063519288441000541640374539201 : Rat) / (7343292236328125 * 2 ^ 468)), ((8285179192654047195861457090021462770585058438625980142745463825702808505582624769068116293396967389060958182949580578443602093359515251427253810997900422207 : Rat) / (7343292236328125 * 2 ^ 468))⟩
def q11EdgeS001G019082P08AtanValue : QI := ⟨((1627694701427 : Rat) / 1099511627776), ((1627694701429 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c3aab1f68c7c6272 : q11EdgeS001G019082P08AtanSeries.lo = N3.frac (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d05fb03ab496d61b : q11EdgeS001G019082P08AtanSeries.hi = N3.frac (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanSeries_exact : atser q11EdgeS001G019082P08AtanRatio = q11EdgeS001G019082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082P08AtanRatio q11EdgeS001G019082P08AtanDown q11EdgeS001G019082P08AtanUp q11EdgeS001G019082P08AtanH0 q11EdgeS001G019082P08AtanP6 q11EdgeS001G019082P08AtanSeries
    q11EdgeS001G019082P08AtanDown_exact q11EdgeS001G019082P08AtanUp_exact q11EdgeS001G019082P08AtanH0_exact q11EdgeS001G019082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P08AtanDown = N3.frac (6230370159) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G019082P08AtanUp = N3.frac (99685922545) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082P08AtanH0 = N3.frac (901723585928314527287989549394531644705279146477425548125826480732228522888227785932299321841765465799832540157) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_34b8f9a6f1d6a5d1
  have hBridge7 : q11EdgeS001G019082P08AtanP6 = N3.frac (3421103371551150294372235486095963524659564260410464334159288195873661112709996684216729176619127758558623284478527681) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_cd9561eaea35fa50
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (6230370159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6230370159 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6230370159 : Int) * (901723585928314527287989549394531644705279146477425548125826480732228522888227785932299321841765465799832540157 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (5618071721434243143981281287651546476952961543977942102187367682766065058571462889867237689058872477996011725391341974963 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanH0) = N3.frac (5618071721434243143981281287651546476952961543977942102187367682766065058571462889867237689058872477996011725391341974963) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6230370159 : Int) * (3421103371551150294372235486095963524659564260410464334159288195873661112709996684216729176619127758558623284478527681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (21314740356966576336180841610693150554391409802004262078879833528252205130707098962332855750592454095532203363737586739957871279 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanP6) = N3.frac (21314740356966576336180841610693150554391409802004262078879833528252205130707098962332855750592454095532203363737586739957871279) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21314740356966576336180841610693150554391409802004262078879833528252205130707098962332855750592454095532203363737586739957871279 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1639595412074352025860064739284088504183954600154174006067679502173246548515930689410219673122496468887092566441352826150605483 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanP6) / (13 : Rat)) = N3.frac (1639595412074352025860064739284088504183954600154174006067679502173246548515930689410219673122496468887092566441352826150605483) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((5618071721434243143981281287651546476952961543977942102187367682766065058571462889867237689058872477996011725391341974963 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (1639595412074352025860064739284088504183954600154174006067679502173246548515930689410219673122496468887092566441352826150605483 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanH0) - ((q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanP6) / (13 : Rat))) = N3.frac (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((5618071721434243143981281287651546476952961543977942102187367682766065058571462889867237689058872477996011725391341974963 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (1639595412074352025860064739284088504183954600154174006067679502173246548515930689410219673122496468887092566441352826150605483 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (26530593595659471217155288376309043964776090641925147734080070947263859573748398836975497927400108082545628820059237880966709572048980799804203 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanH0) + ((q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanP6) / (13 : Rat))) = N3.frac (26530593595659471217155288376309043964776090641925147734080070947263859573748398836975497927400108082545628820059237880966709572048980799804203) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((99685922545 : Int) * 68719476736 - (6230370159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G019082P08AtanUp - q11EdgeS001G019082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((26530593595659471217155288376309043964776090641925147734080070947263859573748398836975497927400108082545628820059237880966709572048980799804203 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 468 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763 : Int) * ((385 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanH0) + ((q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P08AtanUp - q11EdgeS001G019082P08AtanDown)) = N3.frac (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082P08AtanSeries.lo = N3.frac (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3aab1f68c7c6272
  have hBridge52 : q11EdgeS001G019082P08AtanSeries.hi = N3.frac (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d05fb03ab496d61b
  have hInt53 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanH0) - ((q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanP6) / (13 : Rat))) = q11EdgeS001G019082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanH0) + ((q11EdgeS001G019082P08AtanDown * q11EdgeS001G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P08AtanUp - q11EdgeS001G019082P08AtanDown)) = q11EdgeS001G019082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_662e3d5f08e00997 : q11EdgeS001G019082P08AtanShifted.lo = N3.frac (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b94df970607b2483 : q11EdgeS001G019082P08AtanShifted.hi = N3.frac (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanShifted_exact : atanS q11EdgeS001G019082P08AtanReduced = q11EdgeS001G019082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082P08AtanReduced q11EdgeS001G019082P08AtanRatio q11EdgeS001G019082P08AtanIndex q11EdgeS001G019082P08AtanSeries q11EdgeS001G019082P08AtanShifted
    q11EdgeS001G019082P08AtanIndex_exact q11EdgeS001G019082P08AtanRatio_exact q11EdgeS001G019082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P08AtanSeries.lo = N3.frac (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3aab1f68c7c6272
  have hBridge5 : q11EdgeS001G019082P08AtanSeries.hi = N3.frac (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d05fb03ab496d61b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 468 : Nat) : Int) + (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293 : Int) * 1) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293 : Int) * 1 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082P08AtanSeries.lo) = N3.frac (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 468 : Nat) : Int) + (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763 : Int) * 1) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763 : Int) * 1 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082P08AtanSeries.hi) = N3.frac (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082P08AtanShifted.lo = N3.frac (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_662e3d5f08e00997
  have hBridge17 : q11EdgeS001G019082P08AtanShifted.hi = N3.frac (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b94df970607b2483
  have hInt18 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082P08AtanSeries.lo) = q11EdgeS001G019082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082P08AtanSeries.hi) = q11EdgeS001G019082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_83936f94bda1d019 : q11EdgeS001G019082P08AtanPositive.lo = N3.frac (8285179192648932984817268475319890525464295279925505875156280619946885113745925299599455520586392428125909704574719910193804825063519288441000541640374539201) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a84d3bc120f82530 : q11EdgeS001G019082P08AtanPositive.hi = N3.frac (8285179192654047195861457090021462770585058438625980142745463825702808505582624769068116293396967389060958182949580578443602093359515251427253810997900422207) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P08AtanPositive_exact : atanP q11EdgeS001G019082P08AtanMagnitude = q11EdgeS001G019082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082P08AtanMagnitude q11EdgeS001G019082P08AtanReduced q11EdgeS001G019082P08AtanShifted q11EdgeS001G019082P08AtanPositive
    q11EdgeS001G019082P08AtanReduced_exact q11EdgeS001G019082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P08AtanMagnitude = N3.frac (51494635568055559817) (4668700287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4668700287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668700287499999999 rfl
  have hInt7 : (1 : Int) * 4668700287500000000 < (51494635568055559817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46825935280555559816 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082P08AtanShifted.lo = N3.frac (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_662e3d5f08e00997
  have hBridge24 : q11EdgeS001G019082P08AtanShifted.hi = N3.frac (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b94df970607b2483
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 468 : Nat) : Int) - (26530593595926340675214416806543466329999862448380904802584993292624018233382556137851789393617705619133152254451111785021744665837519562494763 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) = (8285179192648932984817268475319890525464295279925505875156280619946885113745925299599455520586392428125909704574719910193804825063519288441000541640374539201 : Int) * 100000000000000000000 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P08AtanShifted.hi) = N3.frac (8285179192648932984817268475319890525464295279925505875156280619946885113745925299599455520586392428125909704574719910193804825063519288441000541640374539201) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 468 : Nat) : Int) - (26530593595658208728687991125249131714926841893776926089037952233279187460531725437133140660769262213397324497778194819690549730372844833582293 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) = (8285179192654047195861457090021462770585058438625980142745463825702808505582624769068116293396967389060958182949580578443602093359515251427253810997900422207 : Int) * 200000000000000000000 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P08AtanShifted.lo) = N3.frac (8285179192654047195861457090021462770585058438625980142745463825702808505582624769068116293396967389060958182949580578443602093359515251427253810997900422207) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082P08AtanPositive.lo = N3.frac (8285179192648932984817268475319890525464295279925505875156280619946885113745925299599455520586392428125909704574719910193804825063519288441000541640374539201) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_83936f94bda1d019
  have hBridge46 : q11EdgeS001G019082P08AtanPositive.hi = N3.frac (8285179192654047195861457090021462770585058438625980142745463825702808505582624769068116293396967389060958182949580578443602093359515251427253810997900422207) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a84d3bc120f82530
  have hInt47 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (8285179192648932984817268475319890525464295279925505875156280619946885113745925299599455520586392428125909704574719910193804825063519288441000541640374539201 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) = (8285179192648932984817268475319890525464295279925505875156280619946885113745925299599455520586392428125909704574719910193804825063519288441000541640374539201 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P08AtanShifted.hi) = q11EdgeS001G019082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (8285179192654047195861457090021462770585058438625980142745463825702808505582624769068116293396967389060958182949580578443602093359515251427253810997900422207 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) = (8285179192654047195861457090021462770585058438625980142745463825702808505582624769068116293396967389060958182949580578443602093359515251427253810997900422207 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P08AtanShifted.lo) = q11EdgeS001G019082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082P08AtanValue_exact : atanI q11EdgeS001G019082P08AtanArgument = q11EdgeS001G019082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082P08AtanArgument q11EdgeS001G019082P08AtanMagnitude q11EdgeS001G019082P08AtanPositive q11EdgeS001G019082P08AtanValue
    q11EdgeS001G019082P08AtanMagnitude_exact q11EdgeS001G019082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P08AtanArgument = N3.frac (51494635568055559817) (4668700287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4668700287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668700287499999999 rfl
  have hInt7 : (0 : Int) * 4668700287500000000 ≤ (51494635568055559817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51494635568055559817 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P08AtanPositive.lo = N3.frac (8285179192648932984817268475319890525464295279925505875156280619946885113745925299599455520586392428125909704574719910193804825063519288441000541640374539201) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_83936f94bda1d019
  have hBridge10 : q11EdgeS001G019082P08AtanPositive.hi = N3.frac (8285179192654047195861457090021462770585058438625980142745463825702808505582624769068116293396967389060958182949580578443602093359515251427253810997900422207) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a84d3bc120f82530
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1627694701427 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) ≤ (8285179192648932984817268475319890525464295279925505875156280619946885113745925299599455520586392428125909704574719910193804825063519288441000541640374539201 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 294199222542932286019004366659500990403711421793217386969885069277654513026686383873040630538612628549977609106322621740848059754148214705878799197432446976 rfl
  have hInt13 : (8285179192648932984817268475319890525464295279925505875156280619946885113745925299599455520586392428125909704574719910193804825063519288441000541640374539201 : Int) * 1099511627776 < ((1627694701427 : Int)+1) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5302458954533240771210788954078133924119327055499131677197589464413268005446477625738630459957366826267893807261926948347368372786184636494121200802567553023 rfl
  have hBridge14 : (rdn q11EdgeS001G019082P08AtanPositive.lo) = N3.frac (1627694701427) 1099511627776 := root129_rdn_cert (1627694701427 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1627694701429 : Int)-1) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) < (8285179192654047195861457090021462770585058438625980142745463825702808505582624769068116293396967389060958182949580578443602093359515251427253810997900422207 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 320675555452579644481394745115040394010551724685094133779671647911236045356342505974767344205396641147094657271788497781350673353793466200944139176228421631 rfl
  have hInt17 : (8285179192654047195861457090021462770585058438625980142745463825702808505582624769068116293396967389060958182949580578443602093359515251427253810997900422207 : Int) * 1099511627776 ≤ (1627694701429 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5275982621623593412748398575622594520512486752607254930387802885779686473116821503636903746290582813670776759096461072306865759186539384999055860823771578368 rfl
  have hBridge18 : (rup q11EdgeS001G019082P08AtanPositive.hi) = N3.frac (1627694701429) 1099511627776 := root129_rup_cert (1627694701429 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082P08AtanValue.lo = N3.frac (1627694701427) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G019082P08AtanValue.hi = N3.frac (1627694701429) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1627694701427 : Int) * 1099511627776 = (1627694701427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082P08AtanPositive.lo) = q11EdgeS001G019082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1627694701429 : Int) * 1099511627776 = (1627694701429 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082P08AtanPositive.hi) = q11EdgeS001G019082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082P08 : EV := ⟨⟨((-228125741225 : Rat) / 274877906944), ((-912502962863 : Rat) / 1099511627776)⟩, ⟨((318403439353 : Rat) / 2199023255552), ((159201721445 : Rat) / 1099511627776)⟩, ⟨((1627694701427 : Rat) / 1099511627776), ((1627694701429 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G019082P08AtU_exact : edge q11EdgeS001G019082P08U q11EdgeS001G019082Y = q11EdgeS001G019082P08 := by
  refine q11Edge082_exact q11EdgeS001G019082P08U q11EdgeS001G019082Y q11EdgeS001G019082P08LogArgument q11EdgeS001G019082P08AtanArgument q11EdgeS001G019082P08LogValue q11EdgeS001G019082P08AtanValue q11EdgeS001G019082P08
    q11EdgeS001G019082P08LogArgument_exact q11EdgeS001G019082P08AtanArgument_exact q11EdgeS001G019082P08LogValue_exact q11EdgeS001G019082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P08U = N3.frac (360462448976388918719) (313151729055571405000) := rfl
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
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (360462448976388918719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360462448976388918719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082P08LogValue.lo = N3.frac (318403439353) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G019082P08LogValue.hi = N3.frac (159201721445) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318403439353 : Int) * (2199023255552 : Int) = (318403439353 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.lo) = N3.frac (318403439353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159201721445 : Int) * (1099511627776 : Int) = (159201721445 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.hi) = N3.frac (159201721445) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082P08AtanValue.lo = N3.frac (1627694701427) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G019082P08AtanValue.hi = N3.frac (1627694701429) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318403439353 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880619816199 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880619816199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (360462448976388918719 : Int) * (-1880619816199 : Int) * (688627934709520461346698690560000 : Int) = (-677892824540617944012066130529081 : Int) * 313151729055571405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.lo) - (1 : Rat))) = N3.frac (-677892824540617944012066130529081) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (1627694701427 : Int) * (2151962295967251441708433408 : Int) = (332465819022507693261484375 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082P08AtanValue.lo) = N3.frac (332465819022507693261484375) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-677892824540617944012066130529081 : Int) * 2151962295967251441708433408 + (332465819022507693261484375 : Int) * 688627934709520461346698690560000) * (688627934709520461346698690560000 : Int) = (-571503762453415482168391130529081 : Int) * 688627934709520461346698690560000 * 2151962295967251441708433408 := rfl
  have hBridge57 : ((q11EdgeS001G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P08AtanValue.lo)) = N3.frac (-571503762453415482168391130529081) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159201721445 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940309906331 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.hi) - (1 : Rat)) = N3.frac (-940309906331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (360462448976388918719 : Int) * (-940309906331 : Int) * (344313967354760230673349345280000 : Int) = (-338946411632831130991289262509989 : Int) * 313151729055571405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.hi) - (1 : Rat))) = N3.frac (-338946411632831130991289262509989) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (1627694701429 : Int) * (2151962295967251441708433408 : Int) = (332465819022916204536640625 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082P08AtanValue.hi) = N3.frac (332465819022916204536640625) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-338946411632831130991289262509989 : Int) * 2151962295967251441708433408 + (332465819022916204536640625 : Int) * 344313967354760230673349345280000) * (344313967354760230673349345280000 : Int) = (-285751880589164538265426762509989 : Int) * 344313967354760230673349345280000 * 2151962295967251441708433408 := rfl
  have hBridge77 : ((q11EdgeS001G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P08AtanValue.hi)) = N3.frac (-285751880589164538265426762509989) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688627934709520461346698690560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-912502964900 : Int) * 688627934709520461346698690560000 ≤ (-571503762453415482168391130529081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137753066270767899876902928646144 rfl
  have hInt80 : (-571503762453415482168391130529081 : Int) * 1099511627776 < ((-912502964900 : Int)+1) * 688627934709520461346698690560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550874868438752561469795761913855 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P08AtanValue.lo))) = N3.frac (-912502964900) 1099511627776 := root129_rdn_cert (-912502964900 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344313967354760230673349345280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-912502962863 : Int)-1) * 344313967354760230673349345280000 < (-285751880589164538265426762509989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31803707632552139862776832065535 rfl
  have hInt84 : (-285751880589164538265426762509989 : Int) * 1099511627776 ≤ (-912502962863 : Int) * 344313967354760230673349345280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312510259722208090810572513214464 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P08AtanValue.hi))) = N3.frac (-912502962863) 1099511627776 := root129_rup_cert (-912502962863 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082P08.g.lo = N3.frac (-228125741225) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-912502964900 : Int) * 274877906944 = (-228125741225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P08AtanValue.lo))) = q11EdgeS001G019082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082P08.g.hi = N3.frac (-912502962863) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-912502962863 : Int) * 1099511627776 = (-912502962863 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P08AtanValue.hi))) = q11EdgeS001G019082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082P08.l.lo = N3.frac (318403439353) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318403439353 : Int) * 2199023255552 = (318403439353 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.lo) = q11EdgeS001G019082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082P08.l.hi = N3.frac (159201721445) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159201721445 : Int) * 1099511627776 = (159201721445 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P08LogValue.hi) = q11EdgeS001G019082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082P08.a.lo = N3.frac (1627694701427) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1627694701427 : Int) * 1099511627776 = (1627694701427 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G019082P08AtanValue.lo = q11EdgeS001G019082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082P08.a.hi = N3.frac (1627694701429) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1627694701429 : Int) * 1099511627776 = (1627694701429 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G019082P08AtanValue.hi = q11EdgeS001G019082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082P08_exact : edge (q11EdgeS001G019082X - pinnedEdge 8) q11EdgeS001G019082Y = q11EdgeS001G019082P08 := by
  rw [q11EdgeS001G019082P08U_exact]
  exact q11EdgeS001G019082P08AtU_exact

end Li2Lean.P0.Q11Data
end
