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
def q11EdgeS001G019082P06U : Rat := ((438750381240281769969 : Rat) / 313151729055571405000)
def q11EdgeS001G019082P06LogArgument : Rat := ((193569938394843223850397795357435430260961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082P06AtanArgument : Rat := ((438750381240281769969 : Rat) / 32680902012500000000)
theorem q11EdgeS001G019082P06U_exact : q11EdgeS001G019082X - pinnedEdge 6 = q11EdgeS001G019082P06U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 32 - (32 : Int) * 313151729055571405000) * (313151729055571405000 : Int) = (438750381240281769969 : Int) * 313151729055571405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G019082X - pinnedEdge 6) = N3.frac (438750381240281769969) (313151729055571405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082P06U = N3.frac (438750381240281769969) (313151729055571405000) := rfl
  have hInt9 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (438750381240281769969 : Int) * 313151729055571405000 = (438750381240281769969 : Int) * 313151729055571405000 := rfl
  have hBridge12 : (q11EdgeS001G019082X - pinnedEdge 6) = q11EdgeS001G019082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082P06LogArgument_exact : q11EdgeS001G019082P06U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082P06LogArgument := by
  have hBridge1 : q11EdgeS001G019082P06U = N3.frac (438750381240281769969) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (438750381240281769969 : Int) * (438750381240281769969 : Int) * (98064005410494004120506671053674025000000 : Int) = (192501897038492597300241545357435430260961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082P06U * q11EdgeS001G019082P06U) = N3.frac (192501897038492597300241545357435430260961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06U ^ 2) = (q11EdgeS001G019082P06U * q11EdgeS001G019082P06U) := pow_two q11EdgeS001G019082P06U
  have hBridge8 : (q11EdgeS001G019082P06U ^ 2) = N3.frac (192501897038492597300241545357435430260961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((192501897038492597300241545357435430260961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (193569938394843223850397795357435430260961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082P06U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (193569938394843223850397795357435430260961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082P06LogArgument = N3.frac (193569938394843223850397795357435430260961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193569938394843223850397795357435430260961 : Int) * 98064005410494004120506671053674025000000 = (193569938394843223850397795357435430260961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082P06U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082P06AtanArgument_exact : q11EdgeS001G019082P06U / q11EdgeS001G019082Y = q11EdgeS001G019082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G019082P06U = N3.frac (438750381240281769969) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (438750381240281769969 : Int) * 62630345811114281 * (32680902012500000000 : Int) = (438750381240281769969 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082P06U / q11EdgeS001G019082Y) = N3.frac (438750381240281769969) (32680902012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082P06AtanArgument = N3.frac (438750381240281769969) (32680902012500000000) := rfl
  have hInt10 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (438750381240281769969 : Int) * 32680902012500000000 = (438750381240281769969 : Int) * 32680902012500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082P06U / q11EdgeS001G019082Y) = q11EdgeS001G019082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082P06LogK : Int := 1
def q11EdgeS001G019082P06LogDown : Rat := ((542585419497 : Rat) / 549755813888)
def q11EdgeS001G019082P06LogUp : Rat := ((1085170838995 : Rat) / 1099511627776)
def q11EdgeS001G019082P06LogY : Rat := ((-7170394391 : Rat) / 1092341233385)
theorem q11EdgeS001G019082P06LogK_exact : logRed q11EdgeS001G019082P06LogArgument = q11EdgeS001G019082P06LogK := by
  have hBridge1 : q11EdgeS001G019082P06LogArgument = N3.frac (193569938394843223850397795357435430260961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2192846409754309843746169057484787915359 : Int) * 193569938394843223850397795357435430260961 + (4328490791995242092325595206873779595222 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082P06LogArgument.num = (193569938394843223850397795357435430260961 : Int) ∧ q11EdgeS001G019082P06LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (-2192846409754309843746169057484787915359) (4328490791995242092325595206873779595222) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193569938394843223850397795357435430260961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193569938394843223850397795357435430260961 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193569938394843223850397795357435430260961 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98064005410494004120506671053674025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98064005410494004120506671053674025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98064005410494004120506671053674025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196128010820988008241013342107348050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193569938394843223850397795357435430260961 : Int) * 1 * (196128010820988008241013342107348050000000 : Int) = (193569938394843223850397795357435430260961 : Int) * 98064005410494004120506671053674025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082P06LogArgument / pow2z (1 : Int)) = N3.frac (193569938394843223850397795357435430260961) (196128010820988008241013342107348050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (196128010820988008241013342107348050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196128010820988008241013342107348049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (193569938394843223850397795357435430260961 : Int) * 3 ≤ (4 : Int) * 196128010820988008241013342107348050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203802228099422361412859982357085909217117 rfl
  have hBridge42 : (q11EdgeS001G019082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (196128010820988008241013342107348050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196128010820988008241013342107348049999999 rfl
  have hInt45 : (2 : Int) * 196128010820988008241013342107348050000000 ≤ (193569938394843223850397795357435430260961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188453793542553655069166701857610190782883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G019082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G019082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193569938394843223850397795357435430260961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G019082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G019082P06LogDown_exact : rdn (q11EdgeS001G019082P06LogArgument / pow2z q11EdgeS001G019082P06LogK) = q11EdgeS001G019082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P06LogArgument = N3.frac (193569938394843223850397795357435430260961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196128010820988008241013342107348050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193569938394843223850397795357435430260961 : Int) * 1 * (196128010820988008241013342107348050000000 : Int) = (193569938394843223850397795357435430260961 : Int) * 98064005410494004120506671053674025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P06LogArgument / pow2z q11EdgeS001G019082P06LogK) = N3.frac (193569938394843223850397795357435430260961) (196128010820988008241013342107348050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196128010820988008241013342107348050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085170838994 : Int) * 196128010820988008241013342107348050000000 ≤ (193569938394843223850397795357435430260961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178246013160991663196734240174295876052736 rfl
  have hInt18 : (193569938394843223850397795357435430260961 : Int) * 1099511627776 < ((1085170838994 : Int)+1) * 196128010820988008241013342107348050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17881997659996345044279101933052173947263 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082P06LogArgument / pow2z q11EdgeS001G019082P06LogK)) = N3.frac (1085170838994) 1099511627776 := root129_rdn_cert (1085170838994 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P06LogDown = N3.frac (542585419497) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085170838994 : Int) * 549755813888 = (542585419497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082P06LogArgument / pow2z q11EdgeS001G019082P06LogK)) = q11EdgeS001G019082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P06LogUp_exact : rup (q11EdgeS001G019082P06LogArgument / pow2z q11EdgeS001G019082P06LogK) = q11EdgeS001G019082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P06LogArgument = N3.frac (193569938394843223850397795357435430260961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196128010820988008241013342107348050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193569938394843223850397795357435430260961 : Int) * 1 * (196128010820988008241013342107348050000000 : Int) = (193569938394843223850397795357435430260961 : Int) * 98064005410494004120506671053674025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P06LogArgument / pow2z q11EdgeS001G019082P06LogK) = N3.frac (193569938394843223850397795357435430260961) (196128010820988008241013342107348050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196128010820988008241013342107348050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085170838995 : Int)-1) * 196128010820988008241013342107348050000000 < (193569938394843223850397795357435430260961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178246013160991663196734240174295876052735 rfl
  have hInt18 : (193569938394843223850397795357435430260961 : Int) * 1099511627776 ≤ (1085170838995 : Int) * 196128010820988008241013342107348050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17881997659996345044279101933052173947264 rfl
  have hBridge19 : (rup (q11EdgeS001G019082P06LogArgument / pow2z q11EdgeS001G019082P06LogK)) = N3.frac (1085170838995) 1099511627776 := root129_rup_cert (1085170838995 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P06LogUp = N3.frac (1085170838995) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085170838995 : Int) * 1099511627776 = (1085170838995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082P06LogArgument / pow2z q11EdgeS001G019082P06LogK)) = q11EdgeS001G019082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P06LogY_exact : logCoordinate q11EdgeS001G019082P06LogDown = q11EdgeS001G019082P06LogY := by
  have hBridge1 : q11EdgeS001G019082P06LogDown = N3.frac (542585419497) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((542585419497 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-7170394391 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082P06LogDown - (1 : Rat)) = N3.frac (-7170394391) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((542585419497 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1092341233385 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082P06LogDown + (1 : Rat)) = N3.frac (1092341233385) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7170394391 : Int) * 549755813888 * (1092341233385 : Int) = (-7170394391 : Int) * 549755813888 * (1092341233385 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082P06LogDown - (1 : Rat)) / (q11EdgeS001G019082P06LogDown + (1 : Rat))) = N3.frac (-7170394391) (1092341233385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082P06LogDown = ((q11EdgeS001G019082P06LogDown - (1 : Rat)) / (q11EdgeS001G019082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082P06LogDown = N3.frac (-7170394391) (1092341233385) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt23 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7170394391 : Int) * 1092341233385 = (-7170394391 : Int) * 1092341233385 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082P06LogDown = q11EdgeS001G019082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082P06LogH0 : Rat := ((1676188081985762844286110507407719781669441643393418588979125958240667810034215817366163758982937458396220902502690612566588 : Rat) / 1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125)
def q11EdgeS001G019082P06LogH1 : Rat := ((468262984562048226978985431276923690528637871578667840029703724781684316183624954502471563897177223 : Rat) / 1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125)
def q11EdgeS001G019082P06LogH2 : Rat := ((235465108948876923406563378529627563245256023211472515886415649584371171808 : Rat) / 1177289308836093822733293212218174919246305190532999970344531312949394953125)
def q11EdgeS001G019082P06LogH3 : Rat := ((140955835489006708014826644938118955566633053179343 : Rat) / 986657780507601096722602477332059434449093599383125)
def q11EdgeS001G019082P06LogH4 : Rat := ((13125765802685195782488404 : Rat) / 118127727645153240817264275)
def q11EdgeS001G019082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P06LogP1 : Rat := ((51414555722484260881 : Rat) / 1193209370153063038558225)
def q11EdgeS001G019082P06LogP2 : Rat := ((2643456540140439057384553130764866896161 : Rat) / 1423748601021069403640119014909176673086715150625)
def q11EdgeS001G019082P06LogP3 : Rat := ((135912143583016056214456883405435654767478425030224661377841 : Rat) / 1698830171480654866859008964239790648263066653005771962979121663707640625)
def q11EdgeS001G019082P06LogP4 : Rat := ((6987862479611260689448987665834787005022504987515796338843216436702961956537921 : Rat) / 2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625)
def q11EdgeS001G019082P06LogP5 : Rat := ((359277844839030200057026507460546606287346364100153374908739438043035513989376538552916499333368401 : Rat) / 2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625)
def q11EdgeS001G019082P06LogP6 : Rat := ((18472110773330372546938327013326544112281962552843706572423027547611045522897875851387189907789011316255153416565821281 : Rat) / 2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625)
theorem q11EdgeS001G019082P06LogH6_exact : hsum (q11EdgeS001G019082P06LogY ^ 2) 6 0 = q11EdgeS001G019082P06LogH6 := by
  have hBridge1 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt2 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge6 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge8 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082P06LogH5_exact : hsum (q11EdgeS001G019082P06LogY ^ 2) 5 1 = q11EdgeS001G019082P06LogH5 := by
  have hBridge1 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt2 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge6 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge8 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51414555722484260881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1193209370153063038558225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH6)) = q11EdgeS001G019082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 5 0 q11EdgeS001G019082P06LogH6 q11EdgeS001G019082P06LogH5 q11EdgeS001G019082P06LogH6_exact hBridge32
theorem q11EdgeS001G019082P06LogH4_exact : hsum (q11EdgeS001G019082P06LogY ^ 2) 4 2 = q11EdgeS001G019082P06LogH4 := by
  have hBridge1 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt2 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge6 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge8 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P06LogH4 = N3.frac (13125765802685195782488404) (118127727645153240817264275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13125303071683693424140475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51414555722484260881 : Int) * (1 : Int) * (13125303071683693424140475 : Int) = (51414555722484260881 : Int) * 1193209370153063038558225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH5) = N3.frac (51414555722484260881) (13125303071683693424140475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13125303071683693424140475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118127727645153240817264275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13125303071683693424140475 + (51414555722484260881 : Int) * 9) * (118127727645153240817264275 : Int) = (13125765802685195782488404 : Int) * 9 * 13125303071683693424140475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH5)) = N3.frac (13125765802685195782488404) (118127727645153240817264275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118127727645153240817264275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118127727645153240817264275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13125765802685195782488404 : Int) * 118127727645153240817264275 = (13125765802685195782488404 : Int) * 118127727645153240817264275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH5)) = q11EdgeS001G019082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 4 1 q11EdgeS001G019082P06LogH5 q11EdgeS001G019082P06LogH4 q11EdgeS001G019082P06LogH5_exact hBridge32
theorem q11EdgeS001G019082P06LogH3_exact : hsum (q11EdgeS001G019082P06LogY ^ 2) 3 3 = q11EdgeS001G019082P06LogH3 := by
  have hBridge1 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt2 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge6 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge8 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P06LogH3 = N3.frac (140955835489006708014826644938118955566633053179343) (986657780507601096722602477332059434449093599383125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P06LogH4 = N3.frac (13125765802685195782488404) (118127727645153240817264275) := rfl
  have hInt19 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118127727645153240817264275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140951111501085870960371782476008490635584799911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51414555722484260881 : Int) * (13125765802685195782488404 : Int) * (140951111501085870960371782476008490635584799911875 : Int) = (674855417262436350694637444352133006893323924 : Int) * 1193209370153063038558225 * 118127727645153240817264275 := rfl
  have hBridge23 : ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH4) = N3.frac (674855417262436350694637444352133006893323924) (140951111501085870960371782476008490635584799911875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140951111501085870960371782476008490635584799911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (986657780507601096722602477332059434449093599383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140951111501085870960371782476008490635584799911875 + (674855417262436350694637444352133006893323924 : Int) * 7) * (986657780507601096722602477332059434449093599383125 : Int) = (140955835489006708014826644938118955566633053179343 : Int) * 7 * 140951111501085870960371782476008490635584799911875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH4)) = N3.frac (140955835489006708014826644938118955566633053179343) (986657780507601096722602477332059434449093599383125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (986657780507601096722602477332059434449093599383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (986657780507601096722602477332059434449093599383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140955835489006708014826644938118955566633053179343 : Int) * 986657780507601096722602477332059434449093599383125 = (140955835489006708014826644938118955566633053179343 : Int) * 986657780507601096722602477332059434449093599383125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH4)) = q11EdgeS001G019082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 3 2 q11EdgeS001G019082P06LogH4 q11EdgeS001G019082P06LogH3 q11EdgeS001G019082P06LogH4_exact hBridge32
theorem q11EdgeS001G019082P06LogH2_exact : hsum (q11EdgeS001G019082P06LogY ^ 2) 2 4 = q11EdgeS001G019082P06LogH2 := by
  have hBridge1 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt2 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge6 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge8 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P06LogH2 = N3.frac (235465108948876923406563378529627563245256023211472515886415649584371171808) (1177289308836093822733293212218174919246305190532999970344531312949394953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P06LogH3 = N3.frac (140955835489006708014826644938118955566633053179343) (986657780507601096722602477332059434449093599383125) := rfl
  have hInt19 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (986657780507601096722602477332059434449093599383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1177289308836093822733293212218174919246305190532999970344531312949394953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51414555722484260881 : Int) * (140955835489006708014826644938118955566633053179343 : Int) * (1177289308836093822733293212218174919246305190532999970344531312949394953125 : Int) = (7247181658158859904736085992579395994985104872521817509386994492181183 : Int) * 1193209370153063038558225 * 986657780507601096722602477332059434449093599383125 := rfl
  have hBridge23 : ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH3) = N3.frac (7247181658158859904736085992579395994985104872521817509386994492181183) (1177289308836093822733293212218174919246305190532999970344531312949394953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1177289308836093822733293212218174919246305190532999970344531312949394953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1177289308836093822733293212218174919246305190532999970344531312949394953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1177289308836093822733293212218174919246305190532999970344531312949394953125 + (7247181658158859904736085992579395994985104872521817509386994492181183 : Int) * 5) * (1177289308836093822733293212218174919246305190532999970344531312949394953125 : Int) = (235465108948876923406563378529627563245256023211472515886415649584371171808 : Int) * 5 * 1177289308836093822733293212218174919246305190532999970344531312949394953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH3)) = N3.frac (235465108948876923406563378529627563245256023211472515886415649584371171808) (1177289308836093822733293212218174919246305190532999970344531312949394953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1177289308836093822733293212218174919246305190532999970344531312949394953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1177289308836093822733293212218174919246305190532999970344531312949394953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235465108948876923406563378529627563245256023211472515886415649584371171808 : Int) * 1177289308836093822733293212218174919246305190532999970344531312949394953125 = (235465108948876923406563378529627563245256023211472515886415649584371171808 : Int) * 1177289308836093822733293212218174919246305190532999970344531312949394953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH3)) = q11EdgeS001G019082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 2 3 q11EdgeS001G019082P06LogH3 q11EdgeS001G019082P06LogH2 q11EdgeS001G019082P06LogH3_exact hBridge32
theorem q11EdgeS001G019082P06LogH1_exact : hsum (q11EdgeS001G019082P06LogY ^ 2) 1 5 = q11EdgeS001G019082P06LogH1 := by
  have hBridge1 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt2 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge6 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge8 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P06LogH1 = N3.frac (468262984562048226978985431276923690528637871578667840029703724781684316183624954502471563897177223) (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P06LogH2 = N3.frac (235465108948876923406563378529627563245256023211472515886415649584371171808) (1177289308836093822733293212218174919246305190532999970344531312949394953125) := rfl
  have hInt19 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1177289308836093822733293212218174919246305190532999970344531312949394953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51414555722484260881 : Int) * (235465108948876923406563378529627563245256023211472515886415649584371171808 : Int) * (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 : Int) = (12106333964752859968911023008825546681249388885941409958584591768258919891652766352866744442848 : Int) * 1193209370153063038558225 * 1177289308836093822733293212218174919246305190532999970344531312949394953125 := rfl
  have hBridge23 : ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH2) = N3.frac (12106333964752859968911023008825546681249388885941409958584591768258919891652766352866744442848) (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 + (12106333964752859968911023008825546681249388885941409958584591768258919891652766352866744442848 : Int) * 3) * (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 : Int) = (468262984562048226978985431276923690528637871578667840029703724781684316183624954502471563897177223 : Int) * 3 * 1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH2)) = N3.frac (468262984562048226978985431276923690528637871578667840029703724781684316183624954502471563897177223) (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (468262984562048226978985431276923690528637871578667840029703724781684316183624954502471563897177223 : Int) * 1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 = (468262984562048226978985431276923690528637871578667840029703724781684316183624954502471563897177223 : Int) * 1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH2)) = q11EdgeS001G019082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 1 4 q11EdgeS001G019082P06LogH2 q11EdgeS001G019082P06LogH1 q11EdgeS001G019082P06LogH2_exact hBridge32
theorem q11EdgeS001G019082P06LogH0_exact : hsum (q11EdgeS001G019082P06LogY ^ 2) 0 6 = q11EdgeS001G019082P06LogH0 := by
  have hBridge1 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt2 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge6 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge8 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P06LogH0 = N3.frac (1676188081985762844286110507407719781669441643393418588979125958240667810034215817366163758982937458396220902502690612566588) (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P06LogH1 = N3.frac (468262984562048226978985431276923690528637871578667840029703724781684316183624954502471563897177223) (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125) := rfl
  have hInt19 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51414555722484260881 : Int) * (468262984562048226978985431276923690528637871578667840029703724781684316183624954502471563897177223 : Int) * (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 : Int) = (24075533312542215777906057052974926152862863506386067299157234841958011951368211586836003786952853606653014841423113463 : Int) * 1193209370153063038558225 * 1404752634684250422357049560761744594945869866569345695859235420569748171791199905208356091458203125 := rfl
  have hBridge23 : ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH1) = N3.frac (24075533312542215777906057052974926152862863506386067299157234841958011951368211586836003786952853606653014841423113463) (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 + (24075533312542215777906057052974926152862863506386067299157234841958011951368211586836003786952853606653014841423113463 : Int) * 1) * (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 : Int) = (1676188081985762844286110507407719781669441643393418588979125958240667810034215817366163758982937458396220902502690612566588 : Int) * 1 * 1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH1)) = N3.frac (1676188081985762844286110507407719781669441643393418588979125958240667810034215817366163758982937458396220902502690612566588) (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1676188081985762844286110507407719781669441643393418588979125958240667810034215817366163758982937458396220902502690612566588 : Int) * 1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 = (1676188081985762844286110507407719781669441643393418588979125958240667810034215817366163758982937458396220902502690612566588 : Int) * 1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P06LogY ^ 2) * q11EdgeS001G019082P06LogH1)) = q11EdgeS001G019082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 0 5 q11EdgeS001G019082P06LogH1 q11EdgeS001G019082P06LogH0 q11EdgeS001G019082P06LogH1_exact hBridge32
theorem q11EdgeS001G019082P06LogP0_exact : (q11EdgeS001G019082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P06LogP0 := by
  have hBridge1 : q11EdgeS001G019082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082P06LogP1_exact : (q11EdgeS001G019082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P06LogP1 := by
  have hBridge1 : q11EdgeS001G019082P06LogP1 = N3.frac (51414555722484260881) (1193209370153063038558225) := rfl
  have hBridge2 : q11EdgeS001G019082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt4 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge8 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge10 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51414555722484260881 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1 * 1193209370153063038558225 := rfl
  have hBridge15 : (q11EdgeS001G019082P06LogP0 * (q11EdgeS001G019082P06LogY ^ 2)) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51414555722484260881 : Int) * 1193209370153063038558225 = (51414555722484260881 : Int) * 1193209370153063038558225 := rfl
  have hBridge19 : (q11EdgeS001G019082P06LogP0 * (q11EdgeS001G019082P06LogY ^ 2)) = q11EdgeS001G019082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 0 q11EdgeS001G019082P06LogP0 q11EdgeS001G019082P06LogP1 q11EdgeS001G019082P06LogP0_exact hBridge19
theorem q11EdgeS001G019082P06LogP2_exact : (q11EdgeS001G019082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P06LogP2 := by
  have hBridge1 : q11EdgeS001G019082P06LogP2 = N3.frac (2643456540140439057384553130764866896161) (1423748601021069403640119014909176673086715150625) := rfl
  have hBridge2 : q11EdgeS001G019082P06LogP1 = N3.frac (51414555722484260881) (1193209370153063038558225) := rfl
  have hBridge3 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt4 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge8 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge10 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge9.trans hBridge8
  have hInt11 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1423748601021069403640119014909176673086715150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51414555722484260881 : Int) * (51414555722484260881 : Int) * (1423748601021069403640119014909176673086715150625 : Int) = (2643456540140439057384553130764866896161 : Int) * 1193209370153063038558225 * 1193209370153063038558225 := rfl
  have hBridge15 : (q11EdgeS001G019082P06LogP1 * (q11EdgeS001G019082P06LogY ^ 2)) = N3.frac (2643456540140439057384553130764866896161) (1423748601021069403640119014909176673086715150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1423748601021069403640119014909176673086715150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1423748601021069403640119014909176673086715150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2643456540140439057384553130764866896161 : Int) * 1423748601021069403640119014909176673086715150625 = (2643456540140439057384553130764866896161 : Int) * 1423748601021069403640119014909176673086715150625 := rfl
  have hBridge19 : (q11EdgeS001G019082P06LogP1 * (q11EdgeS001G019082P06LogY ^ 2)) = q11EdgeS001G019082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 1 q11EdgeS001G019082P06LogP1 q11EdgeS001G019082P06LogP2 q11EdgeS001G019082P06LogP1_exact hBridge19
theorem q11EdgeS001G019082P06LogP3_exact : (q11EdgeS001G019082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P06LogP3 := by
  have hBridge1 : q11EdgeS001G019082P06LogP3 = N3.frac (135912143583016056214456883405435654767478425030224661377841) (1698830171480654866859008964239790648263066653005771962979121663707640625) := rfl
  have hBridge2 : q11EdgeS001G019082P06LogP2 = N3.frac (2643456540140439057384553130764866896161) (1423748601021069403640119014909176673086715150625) := rfl
  have hBridge3 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt4 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge8 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge10 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge9.trans hBridge8
  have hInt11 : (1423748601021069403640119014909176673086715150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1698830171480654866859008964239790648263066653005771962979121663707640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2643456540140439057384553130764866896161 : Int) * (51414555722484260881 : Int) * (1698830171480654866859008964239790648263066653005771962979121663707640625 : Int) = (135912143583016056214456883405435654767478425030224661377841 : Int) * 1423748601021069403640119014909176673086715150625 * 1193209370153063038558225 := rfl
  have hBridge15 : (q11EdgeS001G019082P06LogP2 * (q11EdgeS001G019082P06LogY ^ 2)) = N3.frac (135912143583016056214456883405435654767478425030224661377841) (1698830171480654866859008964239790648263066653005771962979121663707640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1698830171480654866859008964239790648263066653005771962979121663707640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1698830171480654866859008964239790648263066653005771962979121663707640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135912143583016056214456883405435654767478425030224661377841 : Int) * 1698830171480654866859008964239790648263066653005771962979121663707640625 = (135912143583016056214456883405435654767478425030224661377841 : Int) * 1698830171480654866859008964239790648263066653005771962979121663707640625 := rfl
  have hBridge19 : (q11EdgeS001G019082P06LogP2 * (q11EdgeS001G019082P06LogY ^ 2)) = q11EdgeS001G019082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 2 q11EdgeS001G019082P06LogP2 q11EdgeS001G019082P06LogP3 q11EdgeS001G019082P06LogP2_exact hBridge19
theorem q11EdgeS001G019082P06LogP4_exact : (q11EdgeS001G019082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P06LogP4 := by
  have hBridge1 : q11EdgeS001G019082P06LogP4 = N3.frac (6987862479611260689448987665834787005022504987515796338843216436702961956537921) (2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625) := rfl
  have hBridge2 : q11EdgeS001G019082P06LogP3 = N3.frac (135912143583016056214456883405435654767478425030224661377841) (1698830171480654866859008964239790648263066653005771962979121663707640625) := rfl
  have hBridge3 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt4 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge8 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge10 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge9.trans hBridge8
  have hInt11 : (1698830171480654866859008964239790648263066653005771962979121663707640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135912143583016056214456883405435654767478425030224661377841 : Int) * (51414555722484260881 : Int) * (2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625 : Int) = (6987862479611260689448987665834787005022504987515796338843216436702961956537921 : Int) * 1698830171480654866859008964239790648263066653005771962979121663707640625 * 1193209370153063038558225 := rfl
  have hBridge15 : (q11EdgeS001G019082P06LogP3 * (q11EdgeS001G019082P06LogY ^ 2)) = N3.frac (6987862479611260689448987665834787005022504987515796338843216436702961956537921) (2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6987862479611260689448987665834787005022504987515796338843216436702961956537921 : Int) * 2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625 = (6987862479611260689448987665834787005022504987515796338843216436702961956537921 : Int) * 2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625 := rfl
  have hBridge19 : (q11EdgeS001G019082P06LogP3 * (q11EdgeS001G019082P06LogY ^ 2)) = q11EdgeS001G019082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 3 q11EdgeS001G019082P06LogP3 q11EdgeS001G019082P06LogP4 q11EdgeS001G019082P06LogP3_exact hBridge19
theorem q11EdgeS001G019082P06LogP5_exact : (q11EdgeS001G019082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P06LogP5 := by
  have hBridge1 : q11EdgeS001G019082P06LogP5 = N3.frac (359277844839030200057026507460546606287346364100153374908739438043035513989376538552916499333368401) (2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625) := rfl
  have hBridge2 : q11EdgeS001G019082P06LogP4 = N3.frac (6987862479611260689448987665834787005022504987515796338843216436702961956537921) (2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625) := rfl
  have hBridge3 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt4 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge8 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge10 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge9.trans hBridge8
  have hInt11 : (2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6987862479611260689448987665834787005022504987515796338843216436702961956537921 : Int) * (51414555722484260881 : Int) * (2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625 : Int) = (359277844839030200057026507460546606287346364100153374908739438043035513989376538552916499333368401 : Int) * 2027060078909452268913491429670627121134011351470917310042186754068900680795382258597916437890625 * 1193209370153063038558225 := rfl
  have hBridge15 : (q11EdgeS001G019082P06LogP4 * (q11EdgeS001G019082P06LogY ^ 2)) = N3.frac (359277844839030200057026507460546606287346364100153374908739438043035513989376538552916499333368401) (2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (359277844839030200057026507460546606287346364100153374908739438043035513989376538552916499333368401 : Int) * 2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625 = (359277844839030200057026507460546606287346364100153374908739438043035513989376538552916499333368401 : Int) * 2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625 := rfl
  have hBridge19 : (q11EdgeS001G019082P06LogP4 * (q11EdgeS001G019082P06LogY ^ 2)) = q11EdgeS001G019082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 4 q11EdgeS001G019082P06LogP4 q11EdgeS001G019082P06LogP5 q11EdgeS001G019082P06LogP4_exact hBridge19
theorem q11EdgeS001G019082P06LogP6_exact : (q11EdgeS001G019082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P06LogP6 := by
  have hBridge1 : q11EdgeS001G019082P06LogP6 = N3.frac (18472110773330372546938327013326544112281962552843706572423027547611045522897875851387189907789011316255153416565821281) (2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625) := rfl
  have hBridge2 : q11EdgeS001G019082P06LogP5 = N3.frac (359277844839030200057026507460546606287346364100153374908739438043035513989376538552916499333368401) (2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625) := rfl
  have hBridge3 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hInt4 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge8 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge10 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge9.trans hBridge8
  have hInt11 : (2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (359277844839030200057026507460546606287346364100153374908739438043035513989376538552916499333368401 : Int) * (51414555722484260881 : Int) * (2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625 : Int) = (18472110773330372546938327013326544112281962552843706572423027547611045522897875851387189907789011316255153416565821281 : Int) * 2418707080017965803853293797042809244939810650115313424115190189041595746063873664003718503577417756915749277760244140625 * 1193209370153063038558225 := rfl
  have hBridge15 : (q11EdgeS001G019082P06LogP5 * (q11EdgeS001G019082P06LogY ^ 2)) = N3.frac (18472110773330372546938327013326544112281962552843706572423027547611045522897875851387189907789011316255153416565821281) (2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18472110773330372546938327013326544112281962552843706572423027547611045522897875851387189907789011316255153416565821281 : Int) * 2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625 = (18472110773330372546938327013326544112281962552843706572423027547611045522897875851387189907789011316255153416565821281 : Int) * 2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625 := rfl
  have hBridge19 : (q11EdgeS001G019082P06LogP5 * (q11EdgeS001G019082P06LogY ^ 2)) = q11EdgeS001G019082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06LogY ^ 2) 5 q11EdgeS001G019082P06LogP5 q11EdgeS001G019082P06LogP6 q11EdgeS001G019082P06LogP5_exact hBridge19
def q11EdgeS001G019082P06LogPositive : QI := ⟨((747688252231 : Rat) / 1099511627776), ((747688252233 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G019082P06LogPositive_exact : logPos q11EdgeS001G019082P06LogArgument q11EdgeS001G019082P06LogK = q11EdgeS001G019082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082P06LogArgument q11EdgeS001G019082P06LogK q11EdgeS001G019082P06LogDown q11EdgeS001G019082P06LogUp q11EdgeS001G019082P06LogY q11EdgeS001G019082P06LogH0 q11EdgeS001G019082P06LogP6 q11EdgeS001G019082P06LogPositive
    q11EdgeS001G019082P06LogDown_exact q11EdgeS001G019082P06LogUp_exact q11EdgeS001G019082P06LogY_exact q11EdgeS001G019082P06LogH0_exact q11EdgeS001G019082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P06LogDown = N3.frac (542585419497) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G019082P06LogUp = N3.frac (1085170838995) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082P06LogY = N3.frac (-7170394391) (1092341233385) := rfl
  have hBridge7 : q11EdgeS001G019082P06LogH0 = N3.frac (1676188081985762844286110507407719781669441643393418588979125958240667810034215817366163758982937458396220902502690612566588) (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125) := rfl
  have hBridge8 : q11EdgeS001G019082P06LogP6 = N3.frac (18472110773330372546938327013326544112281962552843706572423027547611045522897875851387189907789011316255153416565821281) (2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (542585419497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542585419496 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1092341233385 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092341233384 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7170394391 : Int) * 1 < (0 : Int) * 1092341233385 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7170394390 rfl
  have hBridge16 : q11EdgeS001G019082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G019082P06LogY) = N3.frac (7170394391) (1092341233385) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7170394391) (1092341233385))
  have hInt18 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7170394391 : Int) * (1676188081985762844286110507407719781669441643393418588979125958240667810034215817366163758982937458396220902502690612566588 : Int) * (1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125 : Int) = (-12018929621331762040525333181522477872582308975889990856731059187051384693163594614925821010598730616388058214902250630755816709207908 : Int) * 1092341233385 * 1676164006452450302070332601350666806743288780529912202911826801005825852022264449154576922979150505542614249487849189453125 := rfl
  have hBridge22 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogH0) = N3.frac (-12018929621331762040525333181522477872582308975889990856731059187051384693163594614925821010598730616388058214902250630755816709207908) (1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12018929621331762040525333181522477872582308975889990856731059187051384693163594614925821010598730616388058214902250630755816709207908 : Int) * (1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125 : Int) = (-24037859242663524081050666363044955745164617951779981713462118374102769386327189229851642021197461232776116429804501261511633418415816 : Int) * 1 * 1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogH0)) = N3.frac (-24037859242663524081050666363044955745164617951779981713462118374102769386327189229851642021197461232776116429804501261511633418415816) (1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3152522962796199091370876562690777371464996153888018868623737260937241778581841885532604083514811243540946348602679227600354172191886031343272304342041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7170394391 : Int) * (18472110773330372546938327013326544112281962552843706572423027547611045522897875851387189907789011316255153416565821281 : Int) * (3152522962796199091370876562690777371464996153888018868623737260937241778581841885532604083514811243540946348602679227600354172191886031343272304342041015625 : Int) = (132452319479018775700506964239280434154120658499382554706551912006628726267032591070601056084062133953511479182988051395590834871 : Int) * 1092341233385 * 2886023951532991220547173964255284497922739882682579294148959616074377672414757670923626463718059661499103530522430043935930600613474004150390625 := rfl
  have hBridge32 : ((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) = N3.frac (132452319479018775700506964239280434154120658499382554706551912006628726267032591070601056084062133953511479182988051395590834871) (3152522962796199091370876562690777371464996153888018868623737260937241778581841885532604083514811243540946348602679227600354172191886031343272304342041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1092341233385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7170394391 : Int) * (-7170394391 : Int) * (1193209370153063038558225 : Int) = (51414555722484260881 : Int) * 1092341233385 * 1092341233385 := rfl
  have hBridge37 : (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) = N3.frac (51414555722484260881) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G019082P06LogY ^ 2) = (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogY) := pow_two q11EdgeS001G019082P06LogY
  have hBridge39 : (q11EdgeS001G019082P06LogY ^ 2) = N3.frac (51414555722484260881) (1193209370153063038558225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1193209370153063038558225 - (51414555722484260881 : Int) * 1) * (1193209370153063038558225 : Int) = (1193157955597340554297344 : Int) * 1 * 1193209370153063038558225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2)) = N3.frac (1193157955597340554297344) (1193209370153063038558225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3152522962796199091370876562690777371464996153888018868623737260937241778581841885532604083514811243540946348602679227600354172191886031343272304342041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1193209370153063038558225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3152387122790587750696738383586445548219018172866563238713094851543139932813346076861075968001996994130693229359964593558451207874971096752481894400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1193157955597340554297344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (132452319479018775700506964239280434154120658499382554706551912006628726267032591070601056084062133953511479182988051395590834871 : Int) * 1193209370153063038558225 * (3152387122790587750696738383586445548219018172866563238713094851543139932813346076861075968001996994130693229359964593558451207874971096752481894400000000000 : Int) = (132452319479018775700506964239280434154120658499382554706551912006628726267032591070601056084062133953511479182988051395590834871 : Int) * 3152522962796199091370876562690777371464996153888018868623737260937241778581841885532604083514811243540946348602679227600354172191886031343272304342041015625 * (1193157955597340554297344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) / ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2))) = N3.frac (132452319479018775700506964239280434154120658499382554706551912006628726267032591070601056084062133953511479182988051395590834871) (3152387122790587750696738383586445548219018172866563238713094851543139932813346076861075968001996994130693229359964593558451207874971096752481894400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3152387122790587750696738383586445548219018172866563238713094851543139932813346076861075968001996994130693229359964593558451207874971096752481894400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1576193561395293875348369191793222774109509086433281619356547425771569966406673038430537984000998497065346614679982296779225603937485548376240947200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (132452319479018775700506964239280434154120658499382554706551912006628726267032591070601056084062133953511479182988051395590834871 : Int) * (1576193561395293875348369191793222774109509086433281619356547425771569966406673038430537984000998497065346614679982296779225603937485548376240947200000000000 : Int) = (132452319479018775700506964239280434154120658499382554706551912006628726267032591070601056084062133953511479182988051395590834871 : Int) * 1 * 3152387122790587750696738383586445548219018172866563238713094851543139932813346076861075968001996994130693229359964593558451207874971096752481894400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) / ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2)))) = N3.frac (132452319479018775700506964239280434154120658499382554706551912006628726267032591070601056084062133953511479182988051395590834871) (1576193561395293875348369191793222774109509086433281619356547425771569966406673038430537984000998497065346614679982296779225603937485548376240947200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G019082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G019082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G019082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G019082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1085170838995 : Int) * 549755813888 - (542585419497 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G019082P06LogUp - q11EdgeS001G019082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085170838994 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (542585419497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1085170838994 : Int) = (1 : Int) * 1099511627776 * (542585419497 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G019082P06LogUp - q11EdgeS001G019082P06LogDown) / q11EdgeS001G019082P06LogDown) = N3.frac (1) (1085170838994) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1576193561395293875348369191793222774109509086433281619356547425771569966406673038430537984000998497065346614679982296779225603937485548376240947200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2206670985953411425487716868510511883753312721006594267099166396080197952969342253802753177601397895891485260551975215490915845512479767726737326080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24037859242663524081050666363044955745164617951779981713462118374102769386327189229851642021197461232776116429804501261511633418415816 : Int) * 1576193561395293875348369191793222774109509086433281619356547425771569966406673038430537984000998497065346614679982296779225603937485548376240947200000000000 - (132452319479018775700506964239280434154120658499382554706551912006628726267032591070601056084062133953511479182988051395590834871 : Int) * 1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125) * (2206670985953411425487716868510511883753312721006594267099166396080197952969342253802753177601397895891485260551975215490915845512479767726737326080000000000 : Int) = (-28970669687790956878559424890418798605669200146848584905474107666572743324423012656223128574567605089808968845870151279229053390648921325800052215410498509 : Int) * 1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125 * 1576193561395293875348369191793222774109509086433281619356547425771569966406673038430537984000998497065346614679982296779225603937485548376240947200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) / ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2))))) = N3.frac (-28970669687790956878559424890418798605669200146848584905474107666572743324423012656223128574567605089808968845870151279229053390648921325800052215410498509) (2206670985953411425487716868510511883753312721006594267099166396080197952969342253802753177601397895891485260551975215490915845512479767726737326080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G019082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2206670985953411425487716868510511883753312721006594267099166396080197952969342253802753177601397895891485260551975215490915845512479767726737326080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28970669687790956878559424890418798605669200146848584905474107666572743324423012656223128574567605089808968845870151279229053390648921325800052215410498509 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2206670985953411425487716868510511883753312721006594267099166396080197952969342253802753177601397895891485260551975215490915845512479767726737326080000000000) * (107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000 : Int) = (73270366340295451762169485768920701955343564879995274394593724741962919545602754675001361080880629073427847862499374025569443691026279743615067892206161066735782407 : Int) * 2206670985953411425487716868510511883753312721006594267099166396080197952969342253802753177601397895891485260551975215490915845512479767726737326080000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) / ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2))))) + ((q11EdgeS001G019082P06LogK : Rat) * L2.lo)) = N3.frac (73270366340295451762169485768920701955343564879995274394593724741962919545602754675001361080880629073427847862499374025569443691026279743615067892206161066735782407) (107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1576193561395293875348369191793222774109509086433281619356547425771569966406673038430537984000998497065346614679982296779225603937485548376240947200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (334344088780819912952684374016744224811107988031302161681691878193969386813536705121629269333545135741134130386662911438017552350375722382838988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24037859242663524081050666363044955745164617951779981713462118374102769386327189229851642021197461232776116429804501261511633418415816 : Int) * 1576193561395293875348369191793222774109509086433281619356547425771569966406673038430537984000998497065346614679982296779225603937485548376240947200000000000 + (132452319479018775700506964239280434154120658499382554706551912006628726267032591070601056084062133953511479182988051395590834871 : Int) * 1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125) * (334344088780819912952684374016744224811107988031302161681691878193969386813536705121629269333545135741134130386662911438017552350375722382838988800000000000 : Int) = (-4389495407241054072509003715083682434002519422034709853861953338641651443356342345132996205455632051836017249725332461190163381941936305065683076932751647 : Int) * 1830943058163812661318922932776562896570143501595276869614467276214202769768518844870148176564903411863965527962833288178099096142578125 * 1576193561395293875348369191793222774109509086433281619356547425771569966406673038430537984000998497065346614679982296779225603937485548376240947200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) / ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2))))) = N3.frac (-4389495407241054072509003715083682434002519422034709853861953338641651443356342345132996205455632051836017249725332461190163381941936305065683076932751647) (334344088780819912952684374016744224811107988031302161681691878193969386813536705121629269333545135741134130386662911438017552350375722382838988800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (334344088780819912952684374016744224811107988031302161681691878193969386813536705121629269333545135741134130386662911438017552350375722382838988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085170838994 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11033354929767057127438584342552559418766563605032971335495831980400989764846711269013765888006989479457426302759876077454579227562398838633686630400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4389495407241054072509003715083682434002519422034709853861953338641651443356342345132996205455632051836017249725332461190163381941936305065683076932751647 : Int) * 1085170838994 + (1 : Int) * 334344088780819912952684374016744224811107988031302161681691878193969386813536705121629269333545135741134130386662911438017552350375722382838988800000000000) * (11033354929767057127438584342552559418766563605032971335495831980400989764846711269013765888006989479457426302759876077454579227562398838633686630400000000000 : Int) = (-144853348428787394583469541259857037772142461665982374627944807025360332840712009034649925700017131200663340925326047542867482139873694862151579938780804351 : Int) * 334344088780819912952684374016744224811107988031302161681691878193969386813536705121629269333545135741134130386662911438017552350375722382838988800000000000 * 1085170838994 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) / ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2))))) + ((q11EdgeS001G019082P06LogUp - q11EdgeS001G019082P06LogDown) / q11EdgeS001G019082P06LogDown)) = N3.frac (-144853348428787394583469541259857037772142461665982374627944807025360332840712009034649925700017131200663340925326047542867482139873694862151579938780804351) (11033354929767057127438584342552559418766563605032971335495831980400989764846711269013765888006989479457426302759876077454579227562398838633686630400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G019082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11033354929767057127438584342552559418766563605032971335495831980400989764846711269013765888006989479457426302759876077454579227562398838633686630400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-144853348428787394583469541259857037772142461665982374627944807025360332840712009034649925700017131200663340925326047542867482139873694862151579938780804351 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11033354929767057127438584342552559418766563605032971335495831980400989764846711269013765888006989479457426302759876077454579227562398838633686630400000000000) * (107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000 : Int) = (73270366340394742678383948055268397388777569991428996165279196371968157388541220360810606265818789283558661038202808579600060987082244468657091919216259572913845753 : Int) * 11033354929767057127438584342552559418766563605032971335495831980400989764846711269013765888006989479457426302759876077454579227562398838633686630400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) / ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2))))) + ((q11EdgeS001G019082P06LogUp - q11EdgeS001G019082P06LogDown) / q11EdgeS001G019082P06LogDown)) + ((q11EdgeS001G019082P06LogK : Rat) * L2.hi)) = N3.frac (73270366340394742678383948055268397388777569991428996165279196371968157388541220360810606265818789283558661038202808579600060987082244468657091919216259572913845753) (107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747688252231 : Int) * 107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000 ≤ (73270366340295451762169485768920701955343564879995274394593724741962919545602754675001361080880629073427847862499374025569443691026279743615067892206161066735782407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44331369756257343928128221477423656465847075295326400901907471331928708542111042256219797201137396189661188941921413753640845757405679163243282262696681225513336832 rfl
  have hInt115 : (73270366340295451762169485768920701955343564879995274394593724741962919545602754675001361080880629073427847862499374025569443691026279743615067892206161066735782407 : Int) * 1099511627776 < ((747688252231 : Int)+1) * 107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63416236979749073332014203742816181608045147410073709796294012851674707130220122480242760298930860445665239795968001065251529511758371995288813737303318774486663167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) / ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2))))) + ((q11EdgeS001G019082P06LogK : Rat) * L2.lo))) = N3.frac (747688252231) 1099511627776 := root129_rdn_cert (747688252231 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747688252233 : Int)-1) * 107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000 < (73270366340394742678383948055268397388777569991428996165279196371968157388541220360810606265818789283558661038202808579600060987082244468657091919216259572913845753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45755279930584787042703024178488631935550545814198201425033051243632726077823234641003930240673740266565980540120643863341950113233735948287185180645103289214435327 rfl
  have hInt119 : (73270366340394742678383948055268397388777569991428996165279196371968157388541220360810606265818789283558661038202808579600060987082244468657091919216259572913845753 : Int) * 1099511627776 ≤ (747688252233 : Int) * 107747606736006417260142425220239838073892222705400110698201484183603415672331164736462557500068256635326428737889414818892375269164051158532096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61992326805421630217439401041751206138341676891201909273168432939970689594507930095458627259394516368760448197768770955550425155930315210244910819354896710785564672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) / ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2))))) + ((q11EdgeS001G019082P06LogUp - q11EdgeS001G019082P06LogDown) / q11EdgeS001G019082P06LogDown)) + ((q11EdgeS001G019082P06LogK : Rat) * L2.hi))) = N3.frac (747688252233) 1099511627776 := root129_rup_cert (747688252233 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G019082P06LogPositive.lo = N3.frac (747688252231) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G019082P06LogPositive.hi = N3.frac (747688252233) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747688252231 : Int) * 1099511627776 = (747688252231 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) / ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2))))) + ((q11EdgeS001G019082P06LogK : Rat) * L2.lo))) = q11EdgeS001G019082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747688252233 : Int) * 1099511627776 = (747688252233 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G019082P06LogY * q11EdgeS001G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P06LogY) * q11EdgeS001G019082P06LogP6) / ((1 : Rat) - (q11EdgeS001G019082P06LogY ^ 2))))) + ((q11EdgeS001G019082P06LogUp - q11EdgeS001G019082P06LogDown) / q11EdgeS001G019082P06LogDown)) + ((q11EdgeS001G019082P06LogK : Rat) * L2.hi))) = q11EdgeS001G019082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G019082P06LogValue : QI := ⟨((747688252231 : Rat) / 1099511627776), ((747688252233 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G019082P06LogValue_exact : logI q11EdgeS001G019082P06LogArgument = q11EdgeS001G019082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082P06LogArgument q11EdgeS001G019082P06LogK q11EdgeS001G019082P06LogPositive q11EdgeS001G019082P06LogValue q11EdgeS001G019082P06LogK_exact q11EdgeS001G019082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P06LogArgument = N3.frac (193569938394843223850397795357435430260961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (193569938394843223850397795357435430260961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193569938394843223850397795357435430260960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P06LogPositive.lo = N3.frac (747688252231) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G019082P06LogPositive.hi = N3.frac (747688252233) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G019082P06LogValue.lo = N3.frac (747688252231) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G019082P06LogValue.hi = N3.frac (747688252233) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747688252231 : Int) * 1099511627776 = (747688252231 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G019082P06LogPositive.lo = q11EdgeS001G019082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (747688252233 : Int) * 1099511627776 = (747688252233 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G019082P06LogPositive.hi = q11EdgeS001G019082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082P06AtanMagnitude : Rat := ((438750381240281769969 : Rat) / 32680902012500000000)
def q11EdgeS001G019082P06AtanReduced : Rat := ((32680902012500000000 : Rat) / 438750381240281769969)
def q11EdgeS001G019082P06AtanRatio : Rat := ((32680902012500000000 : Rat) / 438750381240281769969)
def q11EdgeS001G019082P06AtanDown : Rat := ((40949288371 : Rat) / 549755813888)
def q11EdgeS001G019082P06AtanUp : Rat := ((81898576743 : Rat) / 1099511627776)
def q11EdgeS001G019082P06AtanIndex : Nat := 0
theorem q11EdgeS001G019082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082P06AtanArgument = q11EdgeS001G019082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082P06AtanArgument = N3.frac (438750381240281769969) (32680902012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (0 : Int) * 32680902012500000000 ≤ (438750381240281769969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438750381240281769969 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082P06AtanMagnitude = N3.frac (438750381240281769969) (32680902012500000000) := rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (438750381240281769969 : Int) * 32680902012500000000 = (438750381240281769969 : Int) * 32680902012500000000 := rfl
  have hBridge11 : q11EdgeS001G019082P06AtanArgument = q11EdgeS001G019082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082P06AtanMagnitude = q11EdgeS001G019082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G019082P06AtanMagnitude = N3.frac (438750381240281769969) (32680902012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (1 : Int) * 32680902012500000000 < (438750381240281769969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406069479227781769968 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (438750381240281769969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (438750381240281769969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32680902012500000000 * (438750381240281769969 : Int) = (32680902012500000000 : Int) * 1 * (438750381240281769969 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082P06AtanMagnitude) = N3.frac (32680902012500000000) (438750381240281769969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082P06AtanReduced = N3.frac (32680902012500000000) (438750381240281769969) := rfl
  have hInt14 : (438750381240281769969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (438750381240281769969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32680902012500000000 : Int) * 438750381240281769969 = (32680902012500000000 : Int) * 438750381240281769969 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082P06AtanMagnitude) = q11EdgeS001G019082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082P06AtanIndex_exact : atIdx q11EdgeS001G019082P06AtanReduced = q11EdgeS001G019082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G019082P06AtanReduced = N3.frac (32680902012500000000) (438750381240281769969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (438750381240281769969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438750381240281769968 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32680902012500000000 : Int) * 8 < (1 : Int) * 438750381240281769969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177303165140281769968 rfl
  have hBridge13 : q11EdgeS001G019082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082P06AtanIndex]
theorem q11EdgeS001G019082P06AtanRatio_exact : (q11EdgeS001G019082P06AtanReduced - (q11EdgeS001G019082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082P06AtanReduced * ((q11EdgeS001G019082P06AtanIndex : Rat) / 4)) = q11EdgeS001G019082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G019082P06AtanReduced = N3.frac (32680902012500000000) (438750381240281769969) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (438750381240281769969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (438750381240281769969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32680902012500000000 : Int) * 1 - (0 : Int) * 438750381240281769969) * (438750381240281769969 : Int) = (32680902012500000000 : Int) * 438750381240281769969 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082P06AtanReduced - ((q11EdgeS001G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (32680902012500000000) (438750381240281769969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (438750381240281769969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32680902012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 438750381240281769969 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082P06AtanReduced * ((q11EdgeS001G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082P06AtanReduced * ((q11EdgeS001G019082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (438750381240281769969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438750381240281769969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32680902012500000000 : Int) * 1 * (438750381240281769969 : Int) = (32680902012500000000 : Int) * 438750381240281769969 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P06AtanReduced - ((q11EdgeS001G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P06AtanReduced * ((q11EdgeS001G019082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32680902012500000000) (438750381240281769969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082P06AtanRatio = N3.frac (32680902012500000000) (438750381240281769969) := rfl
  have hInt35 : (438750381240281769969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (438750381240281769969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32680902012500000000 : Int) * 438750381240281769969 = (32680902012500000000 : Int) * 438750381240281769969 := rfl
  have hBridge38 : ((q11EdgeS001G019082P06AtanReduced - ((q11EdgeS001G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P06AtanReduced * ((q11EdgeS001G019082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082P06AtanDown_exact : rdn q11EdgeS001G019082P06AtanRatio = q11EdgeS001G019082P06AtanDown := by
  have hBridge1 : q11EdgeS001G019082P06AtanRatio = N3.frac (32680902012500000000) (438750381240281769969) := rfl
  have hInt2 : 0 < (438750381240281769969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81898576742 : Int) * 438750381240281769969 ≤ (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362855619690262539002 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 < ((81898576742 : Int)+1) * 438750381240281769969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75894761550019230966 rfl
  have hBridge5 : (rdn q11EdgeS001G019082P06AtanRatio) = N3.frac (81898576742) 1099511627776 := root129_rdn_cert (81898576742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81898576742 : Int) * 549755813888 = (40949288371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082P06AtanRatio) = q11EdgeS001G019082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082P06AtanUp_exact : rup q11EdgeS001G019082P06AtanRatio = q11EdgeS001G019082P06AtanUp := by
  have hBridge1 : q11EdgeS001G019082P06AtanRatio = N3.frac (32680902012500000000) (438750381240281769969) := rfl
  have hInt2 : 0 < (438750381240281769969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81898576743 : Int)-1) * 438750381240281769969 < (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362855619690262539001 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 ≤ (81898576743 : Int) * 438750381240281769969 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75894761550019230967 rfl
  have hBridge5 : (rup q11EdgeS001G019082P06AtanRatio) = N3.frac (81898576743) 1099511627776 := root129_rup_cert (81898576743 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P06AtanUp = N3.frac (81898576743) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81898576743 : Int) * 1099511627776 = (81898576743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082P06AtanRatio) = q11EdgeS001G019082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082P06AtanH0 : Rat := ((8721682774260995995931888507503704886858117669359227995927064577764256444851449884228073384694009609899909233563482150957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G019082P06AtanH1 : Rat := ((9605018568616147922562092763741743565506727523018099848790324992044520753273503462432432552253083 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G019082P06AtanH2 : Rat := ((19056147709128150644657263671345932656916835385565693468096890345555709917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G019082P06AtanH3 : Rat := ((9004195304585061474011864934672037466686761686959 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G019082P06AtanH4 : Rat := ((3309454405977408387939215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G019082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P06AtanP1 : Rat := ((1676844218091315833641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G019082P06AtanP2 : Rat := ((2811806531746276379313860056949550787316881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G019082P06AtanP3 : Rat := ((4714961525150139447166041202831637214095619604268366878146993721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G019082P06AtanP4 : Rat := ((7906255971971023556128418448223362017312193154518879419973685418504780574971107568161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G019082P06AtanP5 : Rat := ((13257559613349547268695405686311791856301166890036761919280973106678707142772867248674083730173705944304201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G019082P06AtanP6 : Rat := ((22230862183646129058567850969427105512210351582217801965113656763143072466620050700707111050518150956071376344002353230013425841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G019082P06AtanH6_exact : hsum (-q11EdgeS001G019082P06AtanDown ^ 2) 6 0 = q11EdgeS001G019082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge8 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (-1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082P06AtanH5_exact : hsum (-q11EdgeS001G019082P06AtanDown ^ 2) 5 1 = q11EdgeS001G019082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge8 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (-1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1676844218091315833641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH6)) = q11EdgeS001G019082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P06AtanDown ^ 2) 5 0 q11EdgeS001G019082P06AtanH6 q11EdgeS001G019082P06AtanH5 q11EdgeS001G019082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b19e7c7c35591c72 : q11EdgeS001G019082P06AtanH4 = N3.frac (3309454405977408387939215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanH4_exact : hsum (-q11EdgeS001G019082P06AtanDown ^ 2) 4 2 = q11EdgeS001G019082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge8 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (-1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P06AtanH4 = N3.frac (3309454405977408387939215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b19e7c7c35591c72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1676844218091315833641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1676844218091315833641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH5) = N3.frac (-1676844218091315833641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1676844218091315833641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309454405977408387939215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH5)) = N3.frac (3309454405977408387939215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309454405977408387939215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309454405977408387939215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH5)) = q11EdgeS001G019082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P06AtanDown ^ 2) 4 1 q11EdgeS001G019082P06AtanH5 q11EdgeS001G019082P06AtanH4 q11EdgeS001G019082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2cf5e7fdfe8c1fc4 : q11EdgeS001G019082P06AtanH3 = N3.frac (9004195304585061474011864934672037466686761686959) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanH3_exact : hsum (-q11EdgeS001G019082P06AtanDown ^ 2) 3 3 = q11EdgeS001G019082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge8 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (-1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P06AtanH3 = N3.frac (9004195304585061474011864934672037466686761686959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2cf5e7fdfe8c1fc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P06AtanH4 = N3.frac (3309454405977408387939215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b19e7c7c35591c72
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1676844218091315833641 : Int) * (3309454405977408387939215 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5549439485700047481919281108566245347760131815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH4) = N3.frac (-5549439485700047481919281108566245347760131815) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5549439485700047481919281108566245347760131815 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9004195304585061474011864934672037466686761686959 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH4)) = N3.frac (9004195304585061474011864934672037466686761686959) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9004195304585061474011864934672037466686761686959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9004195304585061474011864934672037466686761686959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH4)) = q11EdgeS001G019082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P06AtanDown ^ 2) 3 2 q11EdgeS001G019082P06AtanH4 q11EdgeS001G019082P06AtanH3 q11EdgeS001G019082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_70908f448f9ac464 : q11EdgeS001G019082P06AtanH2 = N3.frac (19056147709128150644657263671345932656916835385565693468096890345555709917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanH2_exact : hsum (-q11EdgeS001G019082P06AtanDown ^ 2) 2 4 = q11EdgeS001G019082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge8 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (-1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P06AtanH2 = N3.frac (19056147709128150644657263671345932656916835385565693468096890345555709917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70908f448f9ac464
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P06AtanH3 = N3.frac (9004195304585061474011864934672037466686761686959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2cf5e7fdfe8c1fc4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1676844218091315833641 : Int) * (9004195304585061474011864934672037466686761686959 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-15098632835058434822375915777196379455527737058123612562725360563187719 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH3) = N3.frac (-15098632835058434822375915777196379455527737058123612562725360563187719) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-15098632835058434822375915777196379455527737058123612562725360563187719 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19056147709128150644657263671345932656916835385565693468096890345555709917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH3)) = N3.frac (19056147709128150644657263671345932656916835385565693468096890345555709917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19056147709128150644657263671345932656916835385565693468096890345555709917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19056147709128150644657263671345932656916835385565693468096890345555709917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH3)) = q11EdgeS001G019082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P06AtanDown ^ 2) 2 3 q11EdgeS001G019082P06AtanH3 q11EdgeS001G019082P06AtanH2 q11EdgeS001G019082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_005c132e30ad984a : q11EdgeS001G019082P06AtanH1 = N3.frac (9605018568616147922562092763741743565506727523018099848790324992044520753273503462432432552253083) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanH1_exact : hsum (-q11EdgeS001G019082P06AtanDown ^ 2) 1 5 = q11EdgeS001G019082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge8 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (-1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P06AtanH1 = N3.frac (9605018568616147922562092763741743565506727523018099848790324992044520753273503462432432552253083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_005c132e30ad984a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P06AtanH2 = N3.frac (19056147709128150644657263671345932656916835385565693468096890345555709917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70908f448f9ac464
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1676844218091315833641 : Int) * (19056147709128150644657263671345932656916835385565693468096890345555709917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-31954191105145613243571574640415389048443271208204640619179136997134650150870894116478425917797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH2) = N3.frac (-31954191105145613243571574640415389048443271208204640619179136997134650150870894116478425917797) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-31954191105145613243571574640415389048443271208204640619179136997134650150870894116478425917797 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9605018568616147922562092763741743565506727523018099848790324992044520753273503462432432552253083 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH2)) = N3.frac (9605018568616147922562092763741743565506727523018099848790324992044520753273503462432432552253083) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9605018568616147922562092763741743565506727523018099848790324992044520753273503462432432552253083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9605018568616147922562092763741743565506727523018099848790324992044520753273503462432432552253083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH2)) = q11EdgeS001G019082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P06AtanDown ^ 2) 1 4 q11EdgeS001G019082P06AtanH2 q11EdgeS001G019082P06AtanH1 q11EdgeS001G019082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1d69069ae78679e7 : q11EdgeS001G019082P06AtanH0 = N3.frac (8721682774260995995931888507503704886858117669359227995927064577764256444851449884228073384694009609899909233563482150957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanH0_exact : hsum (-q11EdgeS001G019082P06AtanDown ^ 2) 0 6 = q11EdgeS001G019082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge8 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (-1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P06AtanH0 = N3.frac (8721682774260995995931888507503704886858117669359227995927064577764256444851449884228073384694009609899909233563482150957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d69069ae78679e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P06AtanH1 = N3.frac (9605018568616147922562092763741743565506727523018099848790324992044520753273503462432432552253083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_005c132e30ad984a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1676844218091315833641 : Int) * (9605018568616147922562092763741743565506727523018099848790324992044520753273503462432432552253083 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-16106119851443714183111425104142910556365311259189457157148967561274815195771540959154299989269282605368589566957365203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH1) = N3.frac (-16106119851443714183111425104142910556365311259189457157148967561274815195771540959154299989269282605368589566957365203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-16106119851443714183111425104142910556365311259189457157148967561274815195771540959154299989269282605368589566957365203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8721682774260995995931888507503704886858117669359227995927064577764256444851449884228073384694009609899909233563482150957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH1)) = N3.frac (8721682774260995995931888507503704886858117669359227995927064577764256444851449884228073384694009609899909233563482150957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8721682774260995995931888507503704886858117669359227995927064577764256444851449884228073384694009609899909233563482150957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8721682774260995995931888507503704886858117669359227995927064577764256444851449884228073384694009609899909233563482150957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P06AtanDown ^ 2)) * q11EdgeS001G019082P06AtanH1)) = q11EdgeS001G019082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P06AtanDown ^ 2) 0 5 q11EdgeS001G019082P06AtanH1 q11EdgeS001G019082P06AtanH0 q11EdgeS001G019082P06AtanH1_exact hBridge33
theorem q11EdgeS001G019082P06AtanP0_exact : (q11EdgeS001G019082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G019082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6282dca13508de22 : q11EdgeS001G019082P06AtanP1 = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanP1_exact : (q11EdgeS001G019082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G019082P06AtanP1 = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6282dca13508de22
  have hBridge2 : q11EdgeS001G019082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge10 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1676844218091315833641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P06AtanP0 * (q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1676844218091315833641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1676844218091315833641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P06AtanP0 * (q11EdgeS001G019082P06AtanDown ^ 2)) = q11EdgeS001G019082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06AtanDown ^ 2) 0 q11EdgeS001G019082P06AtanP0 q11EdgeS001G019082P06AtanP1 q11EdgeS001G019082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f6f375655f0e4edc : q11EdgeS001G019082P06AtanP2 = N3.frac (2811806531746276379313860056949550787316881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanP2_exact : (q11EdgeS001G019082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G019082P06AtanP2 = N3.frac (2811806531746276379313860056949550787316881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6f375655f0e4edc
  have hBridge2 : q11EdgeS001G019082P06AtanP1 = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6282dca13508de22
  have hBridge3 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge10 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1676844218091315833641 : Int) * (1676844218091315833641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2811806531746276379313860056949550787316881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P06AtanP1 * (q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (2811806531746276379313860056949550787316881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2811806531746276379313860056949550787316881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2811806531746276379313860056949550787316881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P06AtanP1 * (q11EdgeS001G019082P06AtanDown ^ 2)) = q11EdgeS001G019082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06AtanDown ^ 2) 1 q11EdgeS001G019082P06AtanP1 q11EdgeS001G019082P06AtanP2 q11EdgeS001G019082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_def19756ba49b615 : q11EdgeS001G019082P06AtanP3 = N3.frac (4714961525150139447166041202831637214095619604268366878146993721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanP3_exact : (q11EdgeS001G019082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G019082P06AtanP3 = N3.frac (4714961525150139447166041202831637214095619604268366878146993721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_def19756ba49b615
  have hBridge2 : q11EdgeS001G019082P06AtanP2 = N3.frac (2811806531746276379313860056949550787316881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6f375655f0e4edc
  have hBridge3 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge10 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2811806531746276379313860056949550787316881 : Int) * (1676844218091315833641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4714961525150139447166041202831637214095619604268366878146993721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P06AtanP2 * (q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (4714961525150139447166041202831637214095619604268366878146993721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4714961525150139447166041202831637214095619604268366878146993721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4714961525150139447166041202831637214095619604268366878146993721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P06AtanP2 * (q11EdgeS001G019082P06AtanDown ^ 2)) = q11EdgeS001G019082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06AtanDown ^ 2) 2 q11EdgeS001G019082P06AtanP2 q11EdgeS001G019082P06AtanP3 q11EdgeS001G019082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_223b12a7ed50ee1b : q11EdgeS001G019082P06AtanP4 = N3.frac (7906255971971023556128418448223362017312193154518879419973685418504780574971107568161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanP4_exact : (q11EdgeS001G019082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G019082P06AtanP4 = N3.frac (7906255971971023556128418448223362017312193154518879419973685418504780574971107568161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_223b12a7ed50ee1b
  have hBridge2 : q11EdgeS001G019082P06AtanP3 = N3.frac (4714961525150139447166041202831637214095619604268366878146993721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_def19756ba49b615
  have hBridge3 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge10 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4714961525150139447166041202831637214095619604268366878146993721 : Int) * (1676844218091315833641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7906255971971023556128418448223362017312193154518879419973685418504780574971107568161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P06AtanP3 * (q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (7906255971971023556128418448223362017312193154518879419973685418504780574971107568161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7906255971971023556128418448223362017312193154518879419973685418504780574971107568161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7906255971971023556128418448223362017312193154518879419973685418504780574971107568161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P06AtanP3 * (q11EdgeS001G019082P06AtanDown ^ 2)) = q11EdgeS001G019082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06AtanDown ^ 2) 3 q11EdgeS001G019082P06AtanP3 q11EdgeS001G019082P06AtanP4 q11EdgeS001G019082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f63e74d376494a68 : q11EdgeS001G019082P06AtanP5 = N3.frac (13257559613349547268695405686311791856301166890036761919280973106678707142772867248674083730173705944304201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanP5_exact : (q11EdgeS001G019082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G019082P06AtanP5 = N3.frac (13257559613349547268695405686311791856301166890036761919280973106678707142772867248674083730173705944304201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f63e74d376494a68
  have hBridge2 : q11EdgeS001G019082P06AtanP4 = N3.frac (7906255971971023556128418448223362017312193154518879419973685418504780574971107568161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_223b12a7ed50ee1b
  have hBridge3 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge10 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7906255971971023556128418448223362017312193154518879419973685418504780574971107568161 : Int) * (1676844218091315833641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13257559613349547268695405686311791856301166890036761919280973106678707142772867248674083730173705944304201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P06AtanP4 * (q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (13257559613349547268695405686311791856301166890036761919280973106678707142772867248674083730173705944304201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13257559613349547268695405686311791856301166890036761919280973106678707142772867248674083730173705944304201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13257559613349547268695405686311791856301166890036761919280973106678707142772867248674083730173705944304201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P06AtanP4 * (q11EdgeS001G019082P06AtanDown ^ 2)) = q11EdgeS001G019082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06AtanDown ^ 2) 4 q11EdgeS001G019082P06AtanP4 q11EdgeS001G019082P06AtanP5 q11EdgeS001G019082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a6196485330785f : q11EdgeS001G019082P06AtanP6 = N3.frac (22230862183646129058567850969427105512210351582217801965113656763143072466620050700707111050518150956071376344002353230013425841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanP6_exact : (q11EdgeS001G019082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G019082P06AtanP6 = N3.frac (22230862183646129058567850969427105512210351582217801965113656763143072466620050700707111050518150956071376344002353230013425841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6a6196485330785f
  have hBridge2 : q11EdgeS001G019082P06AtanP5 = N3.frac (13257559613349547268695405686311791856301166890036761919280973106678707142772867248674083730173705944304201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f63e74d376494a68
  have hBridge3 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40949288371 : Int) * (40949288371 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676844218091315833641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P06AtanDown ^ 2) = (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanDown) := pow_two q11EdgeS001G019082P06AtanDown
  have hBridge10 : (q11EdgeS001G019082P06AtanDown ^ 2) = N3.frac (1676844218091315833641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13257559613349547268695405686311791856301166890036761919280973106678707142772867248674083730173705944304201 : Int) * (1676844218091315833641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (22230862183646129058567850969427105512210351582217801965113656763143072466620050700707111050518150956071376344002353230013425841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P06AtanP5 * (q11EdgeS001G019082P06AtanDown ^ 2)) = N3.frac (22230862183646129058567850969427105512210351582217801965113656763143072466620050700707111050518150956071376344002353230013425841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22230862183646129058567850969427105512210351582217801965113656763143072466620050700707111050518150956071376344002353230013425841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (22230862183646129058567850969427105512210351582217801965113656763143072466620050700707111050518150956071376344002353230013425841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P06AtanP5 * (q11EdgeS001G019082P06AtanDown ^ 2)) = q11EdgeS001G019082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P06AtanDown ^ 2) 5 q11EdgeS001G019082P06AtanP5 q11EdgeS001G019082P06AtanP6 q11EdgeS001G019082P06AtanP5_exact hBridge19
def q11EdgeS001G019082P06AtanSeries : QI := ⟨((1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269 : Rat) / (45045 * 2 ^ 507)), ((1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G019082P06AtanShifted : QI := ⟨((1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269 : Rat) / (45045 * 2 ^ 507)), ((1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G019082P06AtanPositive : QI := ⟨((538698670059119959664156221082167242587916581115900913225583034308253228477143903555592416180451569131371191531880619620411976383510685113480123465847533287900175042288721 : Rat) / (859165191650390625 * 2 ^ 507)), ((538698670059447484497116711880845100017129495631315208509591195878056184076401213192081895910951637433756126997598328631429607448486569088057441053022475853994684118524847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G019082P06AtanValue : QI := ⟨((411340302693 : Rat) / 274877906944), ((822680605387 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_335979b79a47d4ff : q11EdgeS001G019082P06AtanSeries.lo = N3.frac (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_755529a28bab2e07 : q11EdgeS001G019082P06AtanSeries.hi = N3.frac (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanSeries_exact : atser q11EdgeS001G019082P06AtanRatio = q11EdgeS001G019082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082P06AtanRatio q11EdgeS001G019082P06AtanDown q11EdgeS001G019082P06AtanUp q11EdgeS001G019082P06AtanH0 q11EdgeS001G019082P06AtanP6 q11EdgeS001G019082P06AtanSeries
    q11EdgeS001G019082P06AtanDown_exact q11EdgeS001G019082P06AtanUp_exact q11EdgeS001G019082P06AtanH0_exact q11EdgeS001G019082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P06AtanDown = N3.frac (40949288371) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G019082P06AtanUp = N3.frac (81898576743) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082P06AtanH0 = N3.frac (8721682774260995995931888507503704886858117669359227995927064577764256444851449884228073384694009609899909233563482150957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d69069ae78679e7
  have hBridge7 : q11EdgeS001G019082P06AtanP6 = N3.frac (22230862183646129058567850969427105512210351582217801965113656763143072466620050700707111050518150956071376344002353230013425841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6a6196485330785f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (40949288371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40949288371 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (40949288371 : Int) * (8721682774260995995931888507503704886858117669359227995927064577764256444851449884228073384694009609899909233563482150957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (357146703003596821455091245368390008762834988604841457995153780878407891616617279566709941763585017112036599651916622534449546621047 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanH0) = N3.frac (357146703003596821455091245368390008762834988604841457995153780878407891616617279566709941763585017112036599651916622534449546621047) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40949288371 : Int) * (22230862183646129058567850969427105512210351582217801965113656763143072466620050700707111050518150956071376344002353230013425841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (910337986294084099037177677616822448283345348551532888399209612584260118766574727833896104017988512469876143169420058718423066964732195011 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanP6) = N3.frac (910337986294084099037177677616822448283345348551532888399209612584260118766574727833896104017988512469876143169420058718423066964732195011) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (910337986294084099037177677616822448283345348551532888399209612584260118766574727833896104017988512469876143169420058718423066964732195011 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (910337986294084099037177677616822448283345348551532888399209612584260118766574727833896104017988512469876143169420058718423066964732195011 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanP6) / (13 : Rat)) = N3.frac (910337986294084099037177677616822448283345348551532888399209612584260118766574727833896104017988512469876143169420058718423066964732195011) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((357146703003596821455091245368390008762834988604841457995153780878407891616617279566709941763585017112036599651916622534449546621047 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (910337986294084099037177677616822448283345348551532888399209612584260118766574727833896104017988512469876143169420058718423066964732195011 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanH0) - ((q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanP6) / (13 : Rat))) = N3.frac (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((357146703003596821455091245368390008762834988604841457995153780878407891616617279566709941763585017112036599651916622534449546621047 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (910337986294084099037177677616822448283345348551532888399209612584260118766574727833896104017988512469876143169420058718423066964732195011 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1403232579616682103899580120968981067475137228989237284211395080029400806377265308249185183072409571923852767643605150700940438913627971164111450691543793499 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanH0) + ((q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanP6) / (13 : Rat))) = N3.frac (1403232579616682103899580120968981067475137228989237284211395080029400806377265308249185183072409571923852767643605150700940438913627971164111450691543793499) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((81898576743 : Int) * 549755813888 - (40949288371 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G019082P06AtanUp - q11EdgeS001G019082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1403232579616682103899580120968981067475137228989237284211395080029400806377265308249185183072409571923852767643605150700940438913627971164111450691543793499 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanH0) + ((q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P06AtanUp - q11EdgeS001G019082P06AtanDown)) = N3.frac (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082P06AtanSeries.lo = N3.frac (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_335979b79a47d4ff
  have hBridge52 : q11EdgeS001G019082P06AtanSeries.hi = N3.frac (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_755529a28bab2e07
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanH0) - ((q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanP6) / (13 : Rat))) = q11EdgeS001G019082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanH0) + ((q11EdgeS001G019082P06AtanDown * q11EdgeS001G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P06AtanUp - q11EdgeS001G019082P06AtanDown)) = q11EdgeS001G019082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a0188e79dbf8c284 : q11EdgeS001G019082P06AtanShifted.lo = N3.frac (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a7b68849616f76c : q11EdgeS001G019082P06AtanShifted.hi = N3.frac (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanShifted_exact : atanS q11EdgeS001G019082P06AtanReduced = q11EdgeS001G019082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082P06AtanReduced q11EdgeS001G019082P06AtanRatio q11EdgeS001G019082P06AtanIndex q11EdgeS001G019082P06AtanSeries q11EdgeS001G019082P06AtanShifted
    q11EdgeS001G019082P06AtanIndex_exact q11EdgeS001G019082P06AtanRatio_exact q11EdgeS001G019082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P06AtanSeries.lo = N3.frac (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_335979b79a47d4ff
  have hBridge5 : q11EdgeS001G019082P06AtanSeries.hi = N3.frac (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_755529a28bab2e07
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082P06AtanSeries.lo) = N3.frac (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082P06AtanSeries.hi) = N3.frac (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082P06AtanShifted.lo = N3.frac (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0188e79dbf8c284
  have hBridge17 : q11EdgeS001G019082P06AtanShifted.hi = N3.frac (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a7b68849616f76c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082P06AtanSeries.lo) = q11EdgeS001G019082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082P06AtanSeries.hi) = q11EdgeS001G019082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_423eabaf1dfb84a8 : q11EdgeS001G019082P06AtanPositive.lo = N3.frac (538698670059119959664156221082167242587916581115900913225583034308253228477143903555592416180451569131371191531880619620411976383510685113480123465847533287900175042288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1803cf94dc43f034 : q11EdgeS001G019082P06AtanPositive.hi = N3.frac (538698670059447484497116711880845100017129495631315208509591195878056184076401213192081895910951637433756126997598328631429607448486569088057441053022475853994684118524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P06AtanPositive_exact : atanP q11EdgeS001G019082P06AtanMagnitude = q11EdgeS001G019082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082P06AtanMagnitude q11EdgeS001G019082P06AtanReduced q11EdgeS001G019082P06AtanShifted q11EdgeS001G019082P06AtanPositive
    q11EdgeS001G019082P06AtanReduced_exact q11EdgeS001G019082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P06AtanMagnitude = N3.frac (438750381240281769969) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (1 : Int) * 32680902012500000000 < (438750381240281769969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406069479227781769968 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082P06AtanShifted.lo = N3.frac (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0188e79dbf8c284
  have hBridge24 : q11EdgeS001G019082P06AtanShifted.hi = N3.frac (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a7b68849616f76c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1403232579633847529125286159794980096676313153823520194774913589000403092173935824603571943614196582228112410690589330890437968372652074443466130966399975259 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (538698670059119959664156221082167242587916581115900913225583034308253228477143903555592416180451569131371191531880619620411976383510685113480123465847533287900175042288721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P06AtanShifted.hi) = N3.frac (538698670059119959664156221082167242587916581115900913225583034308253228477143903555592416180451569131371191531880619620411976383510685113480123465847533287900175042288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1403232579616675795257335102966174739833831344409670680628129617906484199854650099326562130709545683023851922983213734459268274832621052492257385097432367269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (538698670059447484497116711880845100017129495631315208509591195878056184076401213192081895910951637433756126997598328631429607448486569088057441053022475853994684118524847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P06AtanShifted.lo) = N3.frac (538698670059447484497116711880845100017129495631315208509591195878056184076401213192081895910951637433756126997598328631429607448486569088057441053022475853994684118524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082P06AtanPositive.lo = N3.frac (538698670059119959664156221082167242587916581115900913225583034308253228477143903555592416180451569131371191531880619620411976383510685113480123465847533287900175042288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_423eabaf1dfb84a8
  have hBridge46 : q11EdgeS001G019082P06AtanPositive.hi = N3.frac (538698670059447484497116711880845100017129495631315208509591195878056184076401213192081895910951637433756126997598328631429607448486569088057441053022475853994684118524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1803cf94dc43f034
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (538698670059119959664156221082167242587916581115900913225583034308253228477143903555592416180451569131371191531880619620411976383510685113480123465847533287900175042288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (538698670059119959664156221082167242587916581115900913225583034308253228477143903555592416180451569131371191531880619620411976383510685113480123465847533287900175042288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P06AtanShifted.hi) = q11EdgeS001G019082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (538698670059447484497116711880845100017129495631315208509591195878056184076401213192081895910951637433756126997598328631429607448486569088057441053022475853994684118524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (538698670059447484497116711880845100017129495631315208509591195878056184076401213192081895910951637433756126997598328631429607448486569088057441053022475853994684118524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P06AtanShifted.lo) = q11EdgeS001G019082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082P06AtanValue_exact : atanI q11EdgeS001G019082P06AtanArgument = q11EdgeS001G019082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082P06AtanArgument q11EdgeS001G019082P06AtanMagnitude q11EdgeS001G019082P06AtanPositive q11EdgeS001G019082P06AtanValue
    q11EdgeS001G019082P06AtanMagnitude_exact q11EdgeS001G019082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P06AtanArgument = N3.frac (438750381240281769969) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (0 : Int) * 32680902012500000000 ≤ (438750381240281769969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438750381240281769969 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P06AtanPositive.lo = N3.frac (538698670059119959664156221082167242587916581115900913225583034308253228477143903555592416180451569131371191531880619620411976383510685113480123465847533287900175042288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_423eabaf1dfb84a8
  have hBridge10 : q11EdgeS001G019082P06AtanPositive.hi = N3.frac (538698670059447484497116711880845100017129495631315208509591195878056184076401213192081895910951637433756126997598328631429607448486569088057441053022475853994684118524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1803cf94dc43f034
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1645361210772 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (538698670059119959664156221082167242587916581115900913225583034308253228477143903555592416180451569131371191531880619620411976383510685113480123465847533287900175042288721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 244719182252543887106664597936252782228916223050682043752355619914478405737433156717858465144623372491893735728479085059637663557248160654431030338612305742201263275114496 rfl
  have hInt13 : (538698670059119959664156221082167242587916581115900913225583034308253228477143903555592416180451569131371191531880619620411976383510685113480123465847533287900175042288721 : Int) * 1099511627776 < ((1645361210772 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115265876176854820253550562936792148951744521490357637503198236716113261398915879719438657191363816860795938799172143940875498847804103823320882564862894257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G019082P06AtanPositive.lo) = N3.frac (1645361210772) 1099511627776 := root129_rdn_cert (1645361210772 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1645361210774 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (538698670059447484497116711880845100017129495631315208509591195878056184076401213192081895910951637433756126997598328631429607448486569088057441053022475853994684118524847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 244851486048596914896610767705154184372565529249376311780056921799144793684082825062049236443077559991194940014326506546183112224214958019112999561021247210190240871350271 rfl
  have hInt17 : (538698670059447484497116711880845100017129495631315208509591195878056184076401213192081895910951637433756126997598328631429607448486569088057441053022475853994684118524847 : Int) * 1099511627776 ≤ (1645361210774 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115133572380801792463604393167890746808095215291663369475496934831446873452266211375247885892909629361494734513324722454330050180837306458638913342453952789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G019082P06AtanPositive.hi) = N3.frac (1645361210774) 1099511627776 := root129_rup_cert (1645361210774 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082P06AtanValue.lo = N3.frac (411340302693) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G019082P06AtanValue.hi = N3.frac (822680605387) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1645361210772 : Int) * 274877906944 = (411340302693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082P06AtanPositive.lo) = q11EdgeS001G019082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1645361210774 : Int) * 549755813888 = (822680605387 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082P06AtanPositive.hi) = q11EdgeS001G019082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082P06 : EV := ⟨⟨((-845005727099 : Rat) / 1099511627776), ((-845005727097 : Rat) / 1099511627776)⟩, ⟨((747688252231 : Rat) / 2199023255552), ((747688252233 : Rat) / 2199023255552)⟩, ⟨((411340302693 : Rat) / 274877906944), ((822680605387 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G019082P06AtU_exact : edge q11EdgeS001G019082P06U q11EdgeS001G019082Y = q11EdgeS001G019082P06 := by
  refine q11Edge082_exact q11EdgeS001G019082P06U q11EdgeS001G019082Y q11EdgeS001G019082P06LogArgument q11EdgeS001G019082P06AtanArgument q11EdgeS001G019082P06LogValue q11EdgeS001G019082P06AtanValue q11EdgeS001G019082P06
    q11EdgeS001G019082P06LogArgument_exact q11EdgeS001G019082P06AtanArgument_exact q11EdgeS001G019082P06LogValue_exact q11EdgeS001G019082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P06U = N3.frac (438750381240281769969) (313151729055571405000) := rfl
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
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (438750381240281769969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438750381240281769969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082P06LogValue.lo = N3.frac (747688252231) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G019082P06LogValue.hi = N3.frac (747688252233) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747688252231 : Int) * (2199023255552 : Int) = (747688252231 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.lo) = N3.frac (747688252231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (747688252233 : Int) * (2199023255552 : Int) = (747688252233 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.hi) = N3.frac (747688252233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082P06AtanValue.lo = N3.frac (411340302693) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G019082P06AtanValue.hi = N3.frac (822680605387) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747688252231 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451335003321 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1451335003321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (438750381240281769969 : Int) * (-1451335003321 : Int) * (688627934709520461346698690560000 : Int) = (-636773786014454358716934373067049 : Int) * 313151729055571405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.lo) - (1 : Rat))) = N3.frac (-636773786014454358716934373067049) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537990573991812860427108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (411340302693 : Int) * (537990573991812860427108352 : Int) = (84018575788137642935390625 : Int) * 62630345811114281 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082P06AtanValue.lo) = N3.frac (84018575788137642935390625) (537990573991812860427108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537990573991812860427108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-636773786014454358716934373067049 : Int) * 537990573991812860427108352 + (84018575788137642935390625 : Int) * 688627934709520461346698690560000) * (688627934709520461346698690560000 : Int) = (-529230009005638175759634373067049 : Int) * 688627934709520461346698690560000 * 537990573991812860427108352 := rfl
  have hBridge57 : ((q11EdgeS001G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P06AtanValue.lo)) = N3.frac (-529230009005638175759634373067049) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((747688252233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451335003319 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1451335003319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (438750381240281769969 : Int) * (-1451335003319 : Int) * (688627934709520461346698690560000 : Int) = (-636773786013576857954453809527111 : Int) * 313151729055571405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.hi) - (1 : Rat))) = N3.frac (-636773786013576857954453809527111) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075981147983625720854216704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (822680605387 : Int) * (1075981147983625720854216704 : Int) = (168037151576479541508359375 : Int) * 62630345811114281 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082P06AtanValue.hi) = N3.frac (168037151576479541508359375) (1075981147983625720854216704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075981147983625720854216704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636773786013576857954453809527111 : Int) * 1075981147983625720854216704 + (168037151576479541508359375 : Int) * 688627934709520461346698690560000) * (688627934709520461346698690560000 : Int) = (-529230009004629951389103809527111 : Int) * 688627934709520461346698690560000 * 1075981147983625720854216704 := rfl
  have hBridge77 : ((q11EdgeS001G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P06AtanValue.hi)) = N3.frac (-529230009004629951389103809527111) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688627934709520461346698690560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-845005727099 : Int) * 688627934709520461346698690560000 ≤ (-529230009005638175759634373067049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204667006722276894371707906686976 rfl
  have hInt80 : (-529230009005638175759634373067049 : Int) * 1099511627776 < ((-845005727099 : Int)+1) * 688627934709520461346698690560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483960927987243566974990783873023 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P06AtanValue.lo))) = N3.frac (-845005727099) 1099511627776 := root129_rdn_cert (-845005727099 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688627934709520461346698690560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-845005727097 : Int)-1) * 688627934709520461346698690560000 < (-529230009004629951389103809527111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624593490818249315580836382244863 rfl
  have hInt84 : (-529230009004629951389103809527111 : Int) * 1099511627776 ≤ (-845005727097 : Int) * 688627934709520461346698690560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64034443891271145765862308315136 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P06AtanValue.hi))) = N3.frac (-845005727097) 1099511627776 := root129_rup_cert (-845005727097 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082P06.g.lo = N3.frac (-845005727099) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-845005727099 : Int) * 1099511627776 = (-845005727099 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P06AtanValue.lo))) = q11EdgeS001G019082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082P06.g.hi = N3.frac (-845005727097) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-845005727097 : Int) * 1099511627776 = (-845005727097 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P06AtanValue.hi))) = q11EdgeS001G019082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082P06.l.lo = N3.frac (747688252231) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747688252231 : Int) * 2199023255552 = (747688252231 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.lo) = q11EdgeS001G019082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082P06.l.hi = N3.frac (747688252233) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (747688252233 : Int) * 2199023255552 = (747688252233 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P06LogValue.hi) = q11EdgeS001G019082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082P06.a.lo = N3.frac (411340302693) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (411340302693 : Int) * 274877906944 = (411340302693 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G019082P06AtanValue.lo = q11EdgeS001G019082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082P06.a.hi = N3.frac (822680605387) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (822680605387 : Int) * 549755813888 = (822680605387 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G019082P06AtanValue.hi = q11EdgeS001G019082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082P06_exact : edge (q11EdgeS001G019082X - pinnedEdge 6) q11EdgeS001G019082Y = q11EdgeS001G019082P06 := by
  rw [q11EdgeS001G019082P06U_exact]
  exact q11EdgeS001G019082P06AtU_exact

end Li2Lean.P0.Q11Data
end
