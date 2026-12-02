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
def q11EdgeS001G019082F04U : Rat := ((2161084891045924497469 : Rat) / 313151729055571405000)
def q11EdgeS001G019082F04LogArgument : Rat := ((4671355947663325982766312591225780187405961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082F04AtanArgument : Rat := ((2161084891045924497469 : Rat) / 32680902012500000000)
theorem q11EdgeS001G019082F04U_exact : q11EdgeS001G019082X + frequencyEdge 4 = q11EdgeS001G019082F04U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 2 + (9 : Int) * 313151729055571405000) * (313151729055571405000 : Int) = (2161084891045924497469 : Int) * 313151729055571405000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G019082X + frequencyEdge 4) = N3.frac (2161084891045924497469) (313151729055571405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082F04U = N3.frac (2161084891045924497469) (313151729055571405000) := rfl
  have hInt9 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2161084891045924497469 : Int) * 313151729055571405000 = (2161084891045924497469 : Int) * 313151729055571405000 := rfl
  have hBridge12 : (q11EdgeS001G019082X + frequencyEdge 4) = q11EdgeS001G019082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082F04LogArgument_exact : q11EdgeS001G019082F04U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082F04LogArgument := by
  have hBridge1 : q11EdgeS001G019082F04U = N3.frac (2161084891045924497469) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161084891045924497469 : Int) * (2161084891045924497469 : Int) * (98064005410494004120506671053674025000000 : Int) = (4670287906306975356216156341225780187405961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082F04U * q11EdgeS001G019082F04U) = N3.frac (4670287906306975356216156341225780187405961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04U ^ 2) = (q11EdgeS001G019082F04U * q11EdgeS001G019082F04U) := pow_two q11EdgeS001G019082F04U
  have hBridge8 : (q11EdgeS001G019082F04U ^ 2) = N3.frac (4670287906306975356216156341225780187405961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4670287906306975356216156341225780187405961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (4671355947663325982766312591225780187405961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082F04U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (4671355947663325982766312591225780187405961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082F04LogArgument = N3.frac (4671355947663325982766312591225780187405961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4671355947663325982766312591225780187405961 : Int) * 98064005410494004120506671053674025000000 = (4671355947663325982766312591225780187405961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082F04U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082F04AtanArgument_exact : q11EdgeS001G019082F04U / q11EdgeS001G019082Y = q11EdgeS001G019082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G019082F04U = N3.frac (2161084891045924497469) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2161084891045924497469 : Int) * 62630345811114281 * (32680902012500000000 : Int) = (2161084891045924497469 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082F04U / q11EdgeS001G019082Y) = N3.frac (2161084891045924497469) (32680902012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082F04AtanArgument = N3.frac (2161084891045924497469) (32680902012500000000) := rfl
  have hInt10 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2161084891045924497469 : Int) * 32680902012500000000 = (2161084891045924497469 : Int) * 32680902012500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082F04U / q11EdgeS001G019082Y) = q11EdgeS001G019082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082F04LogK : Int := 6
def q11EdgeS001G019082F04LogDown : Rat := ((409188283493 : Rat) / 549755813888)
def q11EdgeS001G019082F04LogUp : Rat := ((818376566987 : Rat) / 1099511627776)
def q11EdgeS001G019082F04LogY : Rat := ((-140567530395 : Rat) / 958944097381)
theorem q11EdgeS001G019082F04LogK_exact : logRed q11EdgeS001G019082F04LogArgument = q11EdgeS001G019082F04LogK := by
  have hBridge1 : q11EdgeS001G019082F04LogArgument = N3.frac (4671355947663325982766312591225780187405961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23144394245339979103728629266573642660359 : Int) * 4671355947663325982766312591225780187405961 + (1102501404674054973873886531934198028040687 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082F04LogArgument.num = (4671355947663325982766312591225780187405961 : Int) ∧ q11EdgeS001G019082F04LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (-23144394245339979103728629266573642660359) (1102501404674054973873886531934198028040687) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4671355947663325982766312591225780187405961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4671355947663325982766312591225780187405961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4671355947663325982766312591225780187405961 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98064005410494004120506671053674025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98064005410494004120506671053674025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98064005410494004120506671053674025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3138048173135808131856213473717568800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4671355947663325982766312591225780187405961 : Int) * 1 * (3138048173135808131856213473717568800000000 : Int) = (4671355947663325982766312591225780187405961 : Int) * 98064005410494004120506671053674025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082F04LogArgument / pow2z (5 : Int)) = N3.frac (4671355947663325982766312591225780187405961) (3138048173135808131856213473717568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3138048173135808131856213473717568800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3138048173135808131856213473717568799999999 rfl
  have hInt41 : (4 : Int) * 3138048173135808131856213473717568800000000 < (4671355947663325982766312591225780187405961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1461875150446745420874083878807065362217882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G019082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G019082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4671355947663325982766312591225780187405961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G019082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G019082F04LogDown_exact : rdn (q11EdgeS001G019082F04LogArgument / pow2z q11EdgeS001G019082F04LogK) = q11EdgeS001G019082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G019082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F04LogArgument = N3.frac (4671355947663325982766312591225780187405961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6276096346271616263712426947435137600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4671355947663325982766312591225780187405961 : Int) * 1 * (6276096346271616263712426947435137600000000 : Int) = (4671355947663325982766312591225780187405961 : Int) * 98064005410494004120506671053674025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F04LogArgument / pow2z q11EdgeS001G019082F04LogK) = N3.frac (4671355947663325982766312591225780187405961) (6276096346271616263712426947435137600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6276096346271616263712426947435137600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818376566986 : Int) * 6276096346271616263712426947435137600000000 ≤ (4671355947663325982766312591225780187405961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1259396338963267807618681993771240435572736 rfl
  have hInt18 : (4671355947663325982766312591225780187405961 : Int) * 1099511627776 < ((818376566986 : Int)+1) * 6276096346271616263712426947435137600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5016700007308348456093744953663897164427263 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082F04LogArgument / pow2z q11EdgeS001G019082F04LogK)) = N3.frac (818376566986) 1099511627776 := root129_rdn_cert (818376566986 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082F04LogDown = N3.frac (409188283493) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818376566986 : Int) * 549755813888 = (409188283493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082F04LogArgument / pow2z q11EdgeS001G019082F04LogK)) = q11EdgeS001G019082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082F04LogUp_exact : rup (q11EdgeS001G019082F04LogArgument / pow2z q11EdgeS001G019082F04LogK) = q11EdgeS001G019082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G019082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F04LogArgument = N3.frac (4671355947663325982766312591225780187405961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6276096346271616263712426947435137600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4671355947663325982766312591225780187405961 : Int) * 1 * (6276096346271616263712426947435137600000000 : Int) = (4671355947663325982766312591225780187405961 : Int) * 98064005410494004120506671053674025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F04LogArgument / pow2z q11EdgeS001G019082F04LogK) = N3.frac (4671355947663325982766312591225780187405961) (6276096346271616263712426947435137600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6276096346271616263712426947435137600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818376566987 : Int)-1) * 6276096346271616263712426947435137600000000 < (4671355947663325982766312591225780187405961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1259396338963267807618681993771240435572735 rfl
  have hInt18 : (4671355947663325982766312591225780187405961 : Int) * 1099511627776 ≤ (818376566987 : Int) * 6276096346271616263712426947435137600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5016700007308348456093744953663897164427264 rfl
  have hBridge19 : (rup (q11EdgeS001G019082F04LogArgument / pow2z q11EdgeS001G019082F04LogK)) = N3.frac (818376566987) 1099511627776 := root129_rup_cert (818376566987 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082F04LogUp = N3.frac (818376566987) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818376566987 : Int) * 1099511627776 = (818376566987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082F04LogArgument / pow2z q11EdgeS001G019082F04LogK)) = q11EdgeS001G019082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082F04LogY_exact : logCoordinate q11EdgeS001G019082F04LogDown = q11EdgeS001G019082F04LogY := by
  have hBridge1 : q11EdgeS001G019082F04LogDown = N3.frac (409188283493) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409188283493 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140567530395 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082F04LogDown - (1 : Rat)) = N3.frac (-140567530395) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409188283493 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958944097381 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082F04LogDown + (1 : Rat)) = N3.frac (958944097381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140567530395 : Int) * 549755813888 * (958944097381 : Int) = (-140567530395 : Int) * 549755813888 * (958944097381 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082F04LogDown - (1 : Rat)) / (q11EdgeS001G019082F04LogDown + (1 : Rat))) = N3.frac (-140567530395) (958944097381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082F04LogDown = ((q11EdgeS001G019082F04LogDown - (1 : Rat)) / (q11EdgeS001G019082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082F04LogDown = N3.frac (-140567530395) (958944097381) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt23 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140567530395 : Int) * 958944097381 = (-140567530395 : Int) * 958944097381 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082F04LogDown = q11EdgeS001G019082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082F04LogH0 : Rat := ((50999227240652901581262036967580346449026016734715055494523510382501067120012786604298773238035124077510224290330288894652 : Rat) / 50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677)
def q11EdgeS001G019082F04LogH1 : Rat := ((55781045246943435797589105038066690075761780892529637763167111202253430430147841652273828613967437 : Rat) / 165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671)
def q11EdgeS001G019082F04LogH2 : Rat := ((60810289109864771788718452315144801242599617545651029746380911867244060512 : Rat) / 299378405601094364366318315671599700859672618957905617816147166212653258185)
def q11EdgeS001G019082F04LogH3 : Rat := ((9459963381186306835290126158053055634427776613831 : Rat) / 65112427407819412677683666534862266582963435841917)
def q11EdgeS001G019082F04LogH4 : Rat := ((10293144676332612161354996 : Rat) / 91037804408284220294856939)
def q11EdgeS001G019082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082F04LogP1 : Rat := ((19759230601349248856025 : Rat) / 919573781901860811059161)
def q11EdgeS001G019082F04LogP2 : Rat := ((390427193957296598567788821205484771178800625 : Rat) / 845615940361291073736151513439769695882642023921)
def q11EdgeS001G019082F04LogP3 : Rat := ((7714540958439933488504502278620556298935438969767680634012805015625 : Rat) / 777606248314530816535891729017142080154993815475079526795187444708190281)
def q11EdgeS001G019082F04LogP4 : Rat := ((152433393781368497610955996989530808998438664517253779029903465312030301997533413500390625 : Rat) / 715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241)
def q11EdgeS001G019082F04LogP5 : Rat := ((3011966579072336710049948425329600365249442400095091242684340287070213076195343503199678779990240341671884765625 : Rat) / 657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801)
def q11EdgeS001G019082F04LogP6 : Rat := ((59514142199447327595921151465952959656294172331279602114337874951500380346190468017843854240877907181566860062276923780925156494140625 : Rat) / 604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961)
theorem q11EdgeS001G019082F04LogH6_exact : hsum (q11EdgeS001G019082F04LogY ^ 2) 6 0 = q11EdgeS001G019082F04LogH6 := by
  have hBridge1 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt2 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge6 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge8 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082F04LogH5_exact : hsum (q11EdgeS001G019082F04LogY ^ 2) 5 1 = q11EdgeS001G019082F04LogH5 := by
  have hBridge1 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt2 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge6 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge8 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19759230601349248856025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 919573781901860811059161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH6)) = q11EdgeS001G019082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 5 0 q11EdgeS001G019082F04LogH6 q11EdgeS001G019082F04LogH5 q11EdgeS001G019082F04LogH6_exact hBridge32
theorem q11EdgeS001G019082F04LogH4_exact : hsum (q11EdgeS001G019082F04LogY ^ 2) 4 2 = q11EdgeS001G019082F04LogH4 := by
  have hBridge1 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt2 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge6 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge8 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F04LogH4 = N3.frac (10293144676332612161354996) (91037804408284220294856939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10115311600920468921650771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19759230601349248856025 : Int) * (1 : Int) * (10115311600920468921650771 : Int) = (19759230601349248856025 : Int) * 919573781901860811059161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH5) = N3.frac (19759230601349248856025) (10115311600920468921650771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10115311600920468921650771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91037804408284220294856939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10115311600920468921650771 + (19759230601349248856025 : Int) * 9) * (91037804408284220294856939 : Int) = (10293144676332612161354996 : Int) * 9 * 10115311600920468921650771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH5)) = N3.frac (10293144676332612161354996) (91037804408284220294856939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91037804408284220294856939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91037804408284220294856939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10293144676332612161354996 : Int) * 91037804408284220294856939 = (10293144676332612161354996 : Int) * 91037804408284220294856939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH5)) = q11EdgeS001G019082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 4 1 q11EdgeS001G019082F04LogH5 q11EdgeS001G019082F04LogH4 q11EdgeS001G019082F04LogH5_exact hBridge32
theorem q11EdgeS001G019082F04LogH3_exact : hsum (q11EdgeS001G019082F04LogY ^ 2) 3 3 = q11EdgeS001G019082F04LogH3 := by
  have hBridge1 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt2 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge6 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge8 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F04LogH3 = N3.frac (9459963381186306835290126158053055634427776613831) (65112427407819412677683666534862266582963435841917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F04LogH4 = N3.frac (10293144676332612161354996) (91037804408284220294856939) := rfl
  have hInt19 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91037804408284220294856939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9301775343974201811097666647837466654709062263131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19759230601349248856025 : Int) * (10293144676332612161354996 : Int) * (9301775343974201811097666647837466654709062263131 : Int) = (22598291030300717741779930030798425674102050100 : Int) * 919573781901860811059161 * 91037804408284220294856939 := rfl
  have hBridge23 : ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH4) = N3.frac (22598291030300717741779930030798425674102050100) (9301775343974201811097666647837466654709062263131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9301775343974201811097666647837466654709062263131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65112427407819412677683666534862266582963435841917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9301775343974201811097666647837466654709062263131 + (22598291030300717741779930030798425674102050100 : Int) * 7) * (65112427407819412677683666534862266582963435841917 : Int) = (9459963381186306835290126158053055634427776613831 : Int) * 7 * 9301775343974201811097666647837466654709062263131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH4)) = N3.frac (9459963381186306835290126158053055634427776613831) (65112427407819412677683666534862266582963435841917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65112427407819412677683666534862266582963435841917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65112427407819412677683666534862266582963435841917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9459963381186306835290126158053055634427776613831 : Int) * 65112427407819412677683666534862266582963435841917 = (9459963381186306835290126158053055634427776613831 : Int) * 65112427407819412677683666534862266582963435841917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH4)) = q11EdgeS001G019082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 3 2 q11EdgeS001G019082F04LogH4 q11EdgeS001G019082F04LogH3 q11EdgeS001G019082F04LogH4_exact hBridge32
theorem q11EdgeS001G019082F04LogH2_exact : hsum (q11EdgeS001G019082F04LogY ^ 2) 2 4 = q11EdgeS001G019082F04LogH2 := by
  have hBridge1 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt2 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge6 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge8 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F04LogH2 = N3.frac (60810289109864771788718452315144801242599617545651029746380911867244060512) (299378405601094364366318315671599700859672618957905617816147166212653258185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F04LogH3 = N3.frac (9459963381186306835290126158053055634427776613831) (65112427407819412677683666534862266582963435841917) := rfl
  have hInt19 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65112427407819412677683666534862266582963435841917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59875681120218872873263663134319940171934523791581123563229433242530651637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19759230601349248856025 : Int) * (9459963381186306835290126158053055634427776613831 : Int) * (59875681120218872873263663134319940171934523791581123563229433242530651637 : Int) = (186921597929179783090957836164972214133018750813981236630295724942681775 : Int) * 919573781901860811059161 * 65112427407819412677683666534862266582963435841917 := rfl
  have hBridge23 : ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH3) = N3.frac (186921597929179783090957836164972214133018750813981236630295724942681775) (59875681120218872873263663134319940171934523791581123563229433242530651637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59875681120218872873263663134319940171934523791581123563229433242530651637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299378405601094364366318315671599700859672618957905617816147166212653258185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59875681120218872873263663134319940171934523791581123563229433242530651637 + (186921597929179783090957836164972214133018750813981236630295724942681775 : Int) * 5) * (299378405601094364366318315671599700859672618957905617816147166212653258185 : Int) = (60810289109864771788718452315144801242599617545651029746380911867244060512 : Int) * 5 * 59875681120218872873263663134319940171934523791581123563229433242530651637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH3)) = N3.frac (60810289109864771788718452315144801242599617545651029746380911867244060512) (299378405601094364366318315671599700859672618957905617816147166212653258185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299378405601094364366318315671599700859672618957905617816147166212653258185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299378405601094364366318315671599700859672618957905617816147166212653258185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60810289109864771788718452315144801242599617545651029746380911867244060512 : Int) * 299378405601094364366318315671599700859672618957905617816147166212653258185 = (60810289109864771788718452315144801242599617545651029746380911867244060512 : Int) * 299378405601094364366318315671599700859672618957905617816147166212653258185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH3)) = q11EdgeS001G019082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 2 3 q11EdgeS001G019082F04LogH3 q11EdgeS001G019082F04LogH2 q11EdgeS001G019082F04LogH3_exact hBridge32
theorem q11EdgeS001G019082F04LogH1_exact : hsum (q11EdgeS001G019082F04LogY ^ 2) 1 5 = q11EdgeS001G019082F04LogH1 := by
  have hBridge1 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt2 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge6 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge8 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F04LogH1 = N3.frac (55781045246943435797589105038066690075761780892529637763167111202253430430147841652273828613967437) (165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F04LogH2 = N3.frac (60810289109864771788718452315144801242599617545651029746380911867244060512) (299378405601094364366318315671599700859672618957905617816147166212653258185) := rfl
  have hInt19 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (299378405601094364366318315671599700859672618957905617816147166212653258185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55060106531669514813425686876077634436803354879080560809353047928380038628533199174764653488496557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19759230601349248856025 : Int) * (60810289109864771788718452315144801242599617545651029746380911867244060512 : Int) * (55060106531669514813425686876077634436803354879080560809353047928380038628533199174764653488496557 : Int) = (240312905091306994721139387329685212986142004483025651271354424624463933871547492503058375156960 : Int) * 919573781901860811059161 * 299378405601094364366318315671599700859672618957905617816147166212653258185 := rfl
  have hBridge23 : ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH2) = N3.frac (240312905091306994721139387329685212986142004483025651271354424624463933871547492503058375156960) (55060106531669514813425686876077634436803354879080560809353047928380038628533199174764653488496557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55060106531669514813425686876077634436803354879080560809353047928380038628533199174764653488496557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55060106531669514813425686876077634436803354879080560809353047928380038628533199174764653488496557 + (240312905091306994721139387329685212986142004483025651271354424624463933871547492503058375156960 : Int) * 3) * (165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671 : Int) = (55781045246943435797589105038066690075761780892529637763167111202253430430147841652273828613967437 : Int) * 3 * 55060106531669514813425686876077634436803354879080560809353047928380038628533199174764653488496557 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH2)) = N3.frac (55781045246943435797589105038066690075761780892529637763167111202253430430147841652273828613967437) (165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55781045246943435797589105038066690075761780892529637763167111202253430430147841652273828613967437 : Int) * 165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671 = (55781045246943435797589105038066690075761780892529637763167111202253430430147841652273828613967437 : Int) * 165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH2)) = q11EdgeS001G019082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 1 4 q11EdgeS001G019082F04LogH2 q11EdgeS001G019082F04LogH1 q11EdgeS001G019082F04LogH2_exact hBridge32
theorem q11EdgeS001G019082F04LogH0_exact : hsum (q11EdgeS001G019082F04LogY ^ 2) 0 6 = q11EdgeS001G019082F04LogH0 := by
  have hBridge1 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt2 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge6 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge8 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F04LogH0 = N3.frac (50999227240652901581262036967580346449026016734715055494523510382501067120012786604298773238035124077510224290330288894652) (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F04LogH1 = N3.frac (55781045246943435797589105038066690075761780892529637763167111202253430430147841652273828613967437) (165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671) := rfl
  have hInt19 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19759230601349248856025 : Int) * (55781045246943435797589105038066690075761780892529637763167111202253430430147841652273828613967437 : Int) * (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 : Int) = (367396845406217268189391748290853880270441181661515577782183151267176545393630932903190830983071425890471558569617085975 : Int) * 919573781901860811059161 * 165180319595008544440277060628232903310410064637241682428059143785140115885599597524293960465489671 := rfl
  have hBridge23 : ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH1) = N3.frac (367396845406217268189391748290853880270441181661515577782183151267176545393630932903190830983071425890471558569617085975) (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 + (367396845406217268189391748290853880270441181661515577782183151267176545393630932903190830983071425890471558569617085975 : Int) * 1) * (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 : Int) = (50999227240652901581262036967580346449026016734715055494523510382501067120012786604298773238035124077510224290330288894652 : Int) * 1 * 50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH1)) = N3.frac (50999227240652901581262036967580346449026016734715055494523510382501067120012786604298773238035124077510224290330288894652) (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50999227240652901581262036967580346449026016734715055494523510382501067120012786604298773238035124077510224290330288894652 : Int) * 50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 = (50999227240652901581262036967580346449026016734715055494523510382501067120012786604298773238035124077510224290330288894652 : Int) * 50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082F04LogY ^ 2) * q11EdgeS001G019082F04LogH1)) = q11EdgeS001G019082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 0 5 q11EdgeS001G019082F04LogH1 q11EdgeS001G019082F04LogH0 q11EdgeS001G019082F04LogH1_exact hBridge32
theorem q11EdgeS001G019082F04LogP0_exact : (q11EdgeS001G019082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082F04LogP0 := by
  have hBridge1 : q11EdgeS001G019082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082F04LogP1_exact : (q11EdgeS001G019082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082F04LogP1 := by
  have hBridge1 : q11EdgeS001G019082F04LogP1 = N3.frac (19759230601349248856025) (919573781901860811059161) := rfl
  have hBridge2 : q11EdgeS001G019082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt4 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge8 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge10 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19759230601349248856025 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 1 * 919573781901860811059161 := rfl
  have hBridge15 : (q11EdgeS001G019082F04LogP0 * (q11EdgeS001G019082F04LogY ^ 2)) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19759230601349248856025 : Int) * 919573781901860811059161 = (19759230601349248856025 : Int) * 919573781901860811059161 := rfl
  have hBridge19 : (q11EdgeS001G019082F04LogP0 * (q11EdgeS001G019082F04LogY ^ 2)) = q11EdgeS001G019082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 0 q11EdgeS001G019082F04LogP0 q11EdgeS001G019082F04LogP1 q11EdgeS001G019082F04LogP0_exact hBridge19
theorem q11EdgeS001G019082F04LogP2_exact : (q11EdgeS001G019082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082F04LogP2 := by
  have hBridge1 : q11EdgeS001G019082F04LogP2 = N3.frac (390427193957296598567788821205484771178800625) (845615940361291073736151513439769695882642023921) := rfl
  have hBridge2 : q11EdgeS001G019082F04LogP1 = N3.frac (19759230601349248856025) (919573781901860811059161) := rfl
  have hBridge3 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt4 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge8 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge10 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge9.trans hBridge8
  have hInt11 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (845615940361291073736151513439769695882642023921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19759230601349248856025 : Int) * (19759230601349248856025 : Int) * (845615940361291073736151513439769695882642023921 : Int) = (390427193957296598567788821205484771178800625 : Int) * 919573781901860811059161 * 919573781901860811059161 := rfl
  have hBridge15 : (q11EdgeS001G019082F04LogP1 * (q11EdgeS001G019082F04LogY ^ 2)) = N3.frac (390427193957296598567788821205484771178800625) (845615940361291073736151513439769695882642023921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845615940361291073736151513439769695882642023921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (845615940361291073736151513439769695882642023921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (390427193957296598567788821205484771178800625 : Int) * 845615940361291073736151513439769695882642023921 = (390427193957296598567788821205484771178800625 : Int) * 845615940361291073736151513439769695882642023921 := rfl
  have hBridge19 : (q11EdgeS001G019082F04LogP1 * (q11EdgeS001G019082F04LogY ^ 2)) = q11EdgeS001G019082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 1 q11EdgeS001G019082F04LogP1 q11EdgeS001G019082F04LogP2 q11EdgeS001G019082F04LogP1_exact hBridge19
theorem q11EdgeS001G019082F04LogP3_exact : (q11EdgeS001G019082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082F04LogP3 := by
  have hBridge1 : q11EdgeS001G019082F04LogP3 = N3.frac (7714540958439933488504502278620556298935438969767680634012805015625) (777606248314530816535891729017142080154993815475079526795187444708190281) := rfl
  have hBridge2 : q11EdgeS001G019082F04LogP2 = N3.frac (390427193957296598567788821205484771178800625) (845615940361291073736151513439769695882642023921) := rfl
  have hBridge3 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt4 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge8 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge10 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge9.trans hBridge8
  have hInt11 : (845615940361291073736151513439769695882642023921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777606248314530816535891729017142080154993815475079526795187444708190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (390427193957296598567788821205484771178800625 : Int) * (19759230601349248856025 : Int) * (777606248314530816535891729017142080154993815475079526795187444708190281 : Int) = (7714540958439933488504502278620556298935438969767680634012805015625 : Int) * 845615940361291073736151513439769695882642023921 * 919573781901860811059161 := rfl
  have hBridge15 : (q11EdgeS001G019082F04LogP2 * (q11EdgeS001G019082F04LogY ^ 2)) = N3.frac (7714540958439933488504502278620556298935438969767680634012805015625) (777606248314530816535891729017142080154993815475079526795187444708190281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777606248314530816535891729017142080154993815475079526795187444708190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777606248314530816535891729017142080154993815475079526795187444708190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7714540958439933488504502278620556298935438969767680634012805015625 : Int) * 777606248314530816535891729017142080154993815475079526795187444708190281 = (7714540958439933488504502278620556298935438969767680634012805015625 : Int) * 777606248314530816535891729017142080154993815475079526795187444708190281 := rfl
  have hBridge19 : (q11EdgeS001G019082F04LogP2 * (q11EdgeS001G019082F04LogY ^ 2)) = q11EdgeS001G019082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 2 q11EdgeS001G019082F04LogP2 q11EdgeS001G019082F04LogP3 q11EdgeS001G019082F04LogP2_exact hBridge19
theorem q11EdgeS001G019082F04LogP4_exact : (q11EdgeS001G019082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082F04LogP4 := by
  have hBridge1 : q11EdgeS001G019082F04LogP4 = N3.frac (152433393781368497610955996989530808998438664517253779029903465312030301997533413500390625) (715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241) := rfl
  have hBridge2 : q11EdgeS001G019082F04LogP3 = N3.frac (7714540958439933488504502278620556298935438969767680634012805015625) (777606248314530816535891729017142080154993815475079526795187444708190281) := rfl
  have hBridge3 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt4 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge8 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge10 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge9.trans hBridge8
  have hInt11 : (777606248314530816535891729017142080154993815475079526795187444708190281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7714540958439933488504502278620556298935438969767680634012805015625 : Int) * (19759230601349248856025 : Int) * (715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241 : Int) = (152433393781368497610955996989530808998438664517253779029903465312030301997533413500390625 : Int) * 777606248314530816535891729017142080154993815475079526795187444708190281 * 919573781901860811059161 := rfl
  have hBridge15 : (q11EdgeS001G019082F04LogP3 * (q11EdgeS001G019082F04LogY ^ 2)) = N3.frac (152433393781368497610955996989530808998438664517253779029903465312030301997533413500390625) (715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152433393781368497610955996989530808998438664517253779029903465312030301997533413500390625 : Int) * 715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241 = (152433393781368497610955996989530808998438664517253779029903465312030301997533413500390625 : Int) * 715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241 := rfl
  have hBridge19 : (q11EdgeS001G019082F04LogP3 * (q11EdgeS001G019082F04LogY ^ 2)) = q11EdgeS001G019082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 3 q11EdgeS001G019082F04LogP3 q11EdgeS001G019082F04LogP4 q11EdgeS001G019082F04LogP3_exact hBridge19
theorem q11EdgeS001G019082F04LogP5_exact : (q11EdgeS001G019082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082F04LogP5 := by
  have hBridge1 : q11EdgeS001G019082F04LogP5 = N3.frac (3011966579072336710049948425329600365249442400095091242684340287070213076195343503199678779990240341671884765625) (657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801) := rfl
  have hBridge2 : q11EdgeS001G019082F04LogP4 = N3.frac (152433393781368497610955996989530808998438664517253779029903465312030301997533413500390625) (715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241) := rfl
  have hBridge3 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt4 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge8 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge10 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge9.trans hBridge8
  have hInt11 : (715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152433393781368497610955996989530808998438664517253779029903465312030301997533413500390625 : Int) * (19759230601349248856025 : Int) * (657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801 : Int) = (3011966579072336710049948425329600365249442400095091242684340287070213076195343503199678779990240341671884765625 : Int) * 715066318593110581992541388001008239439004608819228062459130492576364138032898690581359136214241 * 919573781901860811059161 := rfl
  have hBridge15 : (q11EdgeS001G019082F04LogP4 * (q11EdgeS001G019082F04LogY ^ 2)) = N3.frac (3011966579072336710049948425329600365249442400095091242684340287070213076195343503199678779990240341671884765625) (657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3011966579072336710049948425329600365249442400095091242684340287070213076195343503199678779990240341671884765625 : Int) * 657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801 = (3011966579072336710049948425329600365249442400095091242684340287070213076195343503199678779990240341671884765625 : Int) * 657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801 := rfl
  have hBridge19 : (q11EdgeS001G019082F04LogP4 * (q11EdgeS001G019082F04LogY ^ 2)) = q11EdgeS001G019082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 4 q11EdgeS001G019082F04LogP4 q11EdgeS001G019082F04LogP5 q11EdgeS001G019082F04LogP4_exact hBridge19
theorem q11EdgeS001G019082F04LogP6_exact : (q11EdgeS001G019082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082F04LogP6 := by
  have hBridge1 : q11EdgeS001G019082F04LogP6 = N3.frac (59514142199447327595921151465952959656294172331279602114337874951500380346190468017843854240877907181566860062276923780925156494140625) (604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961) := rfl
  have hBridge2 : q11EdgeS001G019082F04LogP5 = N3.frac (3011966579072336710049948425329600365249442400095091242684340287070213076195343503199678779990240341671884765625) (657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801) := rfl
  have hBridge3 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hInt4 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge8 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge10 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge9.trans hBridge8
  have hInt11 : (657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3011966579072336710049948425329600365249442400095091242684340287070213076195343503199678779990240341671884765625 : Int) * (19759230601349248856025 : Int) * (604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961 : Int) = (59514142199447327595921151465952959656294172331279602114337874951500380346190468017843854240877907181566860062276923780925156494140625 : Int) * 657556238899307588481462924925837565827994487701994024892744509496544033436612411316825745546130553917139645867021711801 * 919573781901860811059161 := rfl
  have hBridge15 : (q11EdgeS001G019082F04LogP5 * (q11EdgeS001G019082F04LogY ^ 2)) = N3.frac (59514142199447327595921151465952959656294172331279602114337874951500380346190468017843854240877907181566860062276923780925156494140625) (604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59514142199447327595921151465952959656294172331279602114337874951500380346190468017843854240877907181566860062276923780925156494140625 : Int) * 604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961 = (59514142199447327595921151465952959656294172331279602114337874951500380346190468017843854240877907181566860062276923780925156494140625 : Int) * 604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961 := rfl
  have hBridge19 : (q11EdgeS001G019082F04LogP5 * (q11EdgeS001G019082F04LogY ^ 2)) = q11EdgeS001G019082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04LogY ^ 2) 5 q11EdgeS001G019082F04LogP5 q11EdgeS001G019082F04LogP6 q11EdgeS001G019082F04LogP5_exact hBridge19
def q11EdgeS001G019082F04LogPositive : QI := ⟨((4248055840085 : Rat) / 1099511627776), ((531006980019 : Rat) / 137438953472)⟩
theorem q11EdgeS001G019082F04LogPositive_exact : logPos q11EdgeS001G019082F04LogArgument q11EdgeS001G019082F04LogK = q11EdgeS001G019082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082F04LogArgument q11EdgeS001G019082F04LogK q11EdgeS001G019082F04LogDown q11EdgeS001G019082F04LogUp q11EdgeS001G019082F04LogY q11EdgeS001G019082F04LogH0 q11EdgeS001G019082F04LogP6 q11EdgeS001G019082F04LogPositive
    q11EdgeS001G019082F04LogDown_exact q11EdgeS001G019082F04LogUp_exact q11EdgeS001G019082F04LogY_exact q11EdgeS001G019082F04LogH0_exact q11EdgeS001G019082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F04LogDown = N3.frac (409188283493) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G019082F04LogUp = N3.frac (818376566987) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G019082F04LogY = N3.frac (-140567530395) (958944097381) := rfl
  have hBridge7 : q11EdgeS001G019082F04LogH0 = N3.frac (50999227240652901581262036967580346449026016734715055494523510382501067120012786604298773238035124077510224290330288894652) (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677) := rfl
  have hBridge8 : q11EdgeS001G019082F04LogP6 = N3.frac (59514142199447327595921151465952959656294172331279602114337874951500380346190468017843854240877907181566860062276923780925156494140625) (604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409188283493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409188283492 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958944097381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958944097380 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140567530395 : Int) * 1 < (0 : Int) * 958944097381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140567530394 rfl
  have hBridge16 : q11EdgeS001G019082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G019082F04LogY) = N3.frac (140567530395) (958944097381) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140567530395) (958944097381))
  have hInt18 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140567530395 : Int) * (50999227240652901581262036967580346449026016734715055494523510382501067120012786604298773238035124077510224290330288894652 : Int) * (48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937 : Int) = (-7168835425271988722668994943899963979078094925502837214890545301734316828512332493788416644798714873843014788854270188788125962947540 : Int) * 958944097381 * 50631830395246684313072645219289492568755575553053539916741327231233890574619155671395582407052052651619752731760671808677 := rfl
  have hBridge22 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogH0) = N3.frac (-7168835425271988722668994943899963979078094925502837214890545301734316828512332493788416644798714873843014788854270188788125962947540) (48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7168835425271988722668994943899963979078094925502837214890545301734316828512332493788416644798714873843014788854270188788125962947540 : Int) * (48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937 : Int) = (-14337670850543977445337989887799927958156189851005674429781090603468633657024664987576833289597429747686029577708540377576251925895080 : Int) * 1 * 48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogH0)) = N3.frac (-14337670850543977445337989887799927958156189851005674429781090603468633657024664987576833289597429747686029577708540377576251925895080) (48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (579846144124447715814352692290509413947551895697035347224396911478167492022456782666651893044038838439514240479235976551269349248183172528009645275692481141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140567530395 : Int) * (59514142199447327595921151465952959656294172331279602114337874951500380346190468017843854240877907181566860062276923780925156494140625 : Int) * (579846144124447715814352692290509413947551895697035347224396911478167492022456782666651893044038838439514240479235976551269349248183172528009645275692481141 : Int) = (8365755992553164374041168736713741464126339822238513479450695502544738865167189235557541383368554869228888385528823076482295256710243944091796875 : Int) * 958944097381 * 604671477417799760352631884021239943182485096776719118124429027558589823117326160524820067675000655075036132054783596252114787329597002102858961 := rfl
  have hBridge32 : ((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) = N3.frac (8365755992553164374041168736713741464126339822238513479450695502544738865167189235557541383368554869228888385528823076482295256710243944091796875) (579846144124447715814352692290509413947551895697035347224396911478167492022456782666651893044038838439514240479235976551269349248183172528009645275692481141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958944097381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140567530395 : Int) * (-140567530395 : Int) * (919573781901860811059161 : Int) = (19759230601349248856025 : Int) * 958944097381 * 958944097381 := rfl
  have hBridge37 : (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) = N3.frac (19759230601349248856025) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G019082F04LogY ^ 2) = (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogY) := pow_two q11EdgeS001G019082F04LogY
  have hBridge39 : (q11EdgeS001G019082F04LogY ^ 2) = N3.frac (19759230601349248856025) (919573781901860811059161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 919573781901860811059161 - (19759230601349248856025 : Int) * 1) * (919573781901860811059161 : Int) = (899814551300511562203136 : Int) * 1 * 919573781901860811059161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2)) = N3.frac (899814551300511562203136) (919573781901860811059161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (579846144124447715814352692290509413947551895697035347224396911478167492022456782666651893044038838439514240479235976551269349248183172528009645275692481141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (919573781901860811059161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (567386770118196516363851672448186369233651186068474649788235305270721916527359465523363071766118378096120039929586575441564340450793434414730420586719215616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (899814551300511562203136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8365755992553164374041168736713741464126339822238513479450695502544738865167189235557541383368554869228888385528823076482295256710243944091796875 : Int) * 919573781901860811059161 * (567386770118196516363851672448186369233651186068474649788235305270721916527359465523363071766118378096120039929586575441564340450793434414730420586719215616 : Int) = (8365755992553164374041168736713741464126339822238513479450695502544738865167189235557541383368554869228888385528823076482295256710243944091796875 : Int) * 579846144124447715814352692290509413947551895697035347224396911478167492022456782666651893044038838439514240479235976551269349248183172528009645275692481141 * (899814551300511562203136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) / ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2))) = N3.frac (8365755992553164374041168736713741464126339822238513479450695502544738865167189235557541383368554869228888385528823076482295256710243944091796875) (567386770118196516363851672448186369233651186068474649788235305270721916527359465523363071766118378096120039929586575441564340450793434414730420586719215616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (567386770118196516363851672448186369233651186068474649788235305270721916527359465523363071766118378096120039929586575441564340450793434414730420586719215616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (283693385059098258181925836224093184616825593034237324894117652635360958263679732761681535883059189048060019964793287720782170225396717207365210293359607808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8365755992553164374041168736713741464126339822238513479450695502544738865167189235557541383368554869228888385528823076482295256710243944091796875 : Int) * (283693385059098258181925836224093184616825593034237324894117652635360958263679732761681535883059189048060019964793287720782170225396717207365210293359607808 : Int) = (8365755992553164374041168736713741464126339822238513479450695502544738865167189235557541383368554869228888385528823076482295256710243944091796875 : Int) * 1 * 567386770118196516363851672448186369233651186068474649788235305270721916527359465523363071766118378096120039929586575441564340450793434414730420586719215616 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) / ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2)))) = N3.frac (8365755992553164374041168736713741464126339822238513479450695502544738865167189235557541383368554869228888385528823076482295256710243944091796875) (283693385059098258181925836224093184616825593034237324894117652635360958263679732761681535883059189048060019964793287720782170225396717207365210293359607808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G019082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G019082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G019082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G019082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818376566987 : Int) * 549755813888 - (409188283493 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G019082F04LogUp - q11EdgeS001G019082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818376566986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409188283493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (818376566986 : Int) = (1 : Int) * 1099511627776 * (409188283493 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G019082F04LogUp - q11EdgeS001G019082F04LogDown) / q11EdgeS001G019082F04LogDown) = N3.frac (1) (818376566986) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (283693385059098258181925836224093184616825593034237324894117652635360958263679732761681535883059189048060019964793287720782170225396717207365210293359607808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14337670850543977445337989887799927958156189851005674429781090603468633657024664987576833289597429747686029577708540377576251925895080 : Int) * 283693385059098258181925836224093184616825593034237324894117652635360958263679732761681535883059189048060019964793287720782170225396717207365210293359607808 - (8365755992553164374041168736713741464126339822238513479450695502544738865167189235557541383368554869228888385528823076482295256710243944091796875 : Int) * 48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937) * (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 : Int) = (-586420221107499066328884274791952859109714270553181708450575564582578103652314547548276121875164213908810682503538036513042159211061429606273900796532713165 : Int) * 48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937 * 283693385059098258181925836224093184616825593034237324894117652635360958263679732761681535883059189048060019964793287720782170225396717207365210293359607808 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) / ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2))))) = N3.frac (-586420221107499066328884274791952859109714270553181708450575564582578103652314547548276121875164213908810682503538036513042159211061429606273900796532713165) (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G019082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-586420221107499066328884274791952859109714270553181708450575564582578103652314547548276121875164213908810682503538036513042159211061429606273900796532713165 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656) * (946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000 : Int) = (3658539351833237422635535210696892631509140531328009444991430255394859004838984828386527702851218550776196267113911493835529667401482221175867322596553710237228114952570831 : Int) * 1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) / ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2))))) + ((q11EdgeS001G019082F04LogK : Rat) * L2.lo)) = N3.frac (3658539351833237422635535210696892631509140531328009444991430255394859004838984828386527702851218550776196267113911493835529667401482221175867322596553710237228114952570831) (946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (283693385059098258181925836224093184616825593034237324894117652635360958263679732761681535883059189048060019964793287720782170225396717207365210293359607808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14337670850543977445337989887799927958156189851005674429781090603468633657024664987576833289597429747686029577708540377576251925895080 : Int) * 283693385059098258181925836224093184616825593034237324894117652635360958263679732761681535883059189048060019964793287720782170225396717207365210293359607808 + (8365755992553164374041168736713741464126339822238513479450695502544738865167189235557541383368554869228888385528823076482295256710243944091796875 : Int) * 48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937) * (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 : Int) = (-586420220990378482433139973555376496795721890055412950939236375870268366616688203435935472577358634541650914334333599115638636140309296012330485579247556915 : Int) * 48553094897117712161432499788493607261482822481134076713826365932615539067975089663138763811921333959090791430988646438485938488774937 * 283693385059098258181925836224093184616825593034237324894117652635360958263679732761681535883059189048060019964793287720782170225396717207365210293359607808 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) / ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2))))) = N3.frac (-586420220990378482433139973555376496795721890055412950939236375870268366616688203435935472577358634541650914334333599115638636140309296012330485579247556915) (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818376566986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-586420220990378482433139973555376496795721890055412950939236375870268366616688203435935472577358634541650914334333599115638636140309296012330485579247556915 : Int) * 818376566986 + (1 : Int) * 1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656) * (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 : Int) = (-586420220987951905505690314694044784107976645426547358584068440609444635501597442359125426543370577555095913033632634448399616185102267863208670102657472819 : Int) * 1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 * 818376566986 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) / ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2))))) + ((q11EdgeS001G019082F04LogUp - q11EdgeS001G019082F04LogDown) / q11EdgeS001G019082F04LogDown)) = N3.frac (-586420220987951905505690314694044784107976645426547358584068440609444635501597442359125426543370577555095913033632634448399616185102267863208670102657472819) (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G019082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-586420220987951905505690314694044784107976645426547358584068440609444635501597442359125426543370577555095913033632634448399616185102267863208670102657472819 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656) * (946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000 : Int) = (3658539351890241951079400549151325215244310185338804210282841559334950822597673777303838348707536159194520448659642984926619423348824368920684141712832312107149483948390449 : Int) * 1985853695413687807273480853568652292317779151239661274258823568447526707845758129331770751181414323336420139753553014045475191577777020451556472053517254656 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) / ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2))))) + ((q11EdgeS001G019082F04LogUp - q11EdgeS001G019082F04LogDown) / q11EdgeS001G019082F04LogDown)) + ((q11EdgeS001G019082F04LogK : Rat) * L2.hi)) = N3.frac (3658539351890241951079400549151325215244310185338804210282841559334950822597673777303838348707536159194520448659642984926619423348824368920684141712832312107149483948390449) (946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248055840085 : Int) * 946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000 ≤ (3658539351833237422635535210696892631509140531328009444991430255394859004838984828386527702851218550776196267113911493835529667401482221175867322596553710237228114952570831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 655320991049713901190559069953999618151896138149893818716974314775785311115249137723932866484722809932097724956103007689033196110142176865200581600039785733199428747001856 rfl
  have hInt115 : (3658539351833237422635535210696892631509140531328009444991430255394859004838984828386527702851218550776196267113911493835529667401482221175867322596553710237228114952570831 : Int) * 1099511627776 < ((4248055840085 : Int)+1) * 946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291607841678523159009884604881516497188231402075927330278817868359975333723922333553194757636663872261858716805654372818185732979297701813863440489688214266800571252998143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) / ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2))))) + ((q11EdgeS001G019082F04LogK : Rat) * L2.lo))) = N3.frac (4248055840085) 1099511627776 := root129_rdn_cert (4248055840085 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248055840152 : Int)-1) * 946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000 < (3658539351890241951079400549151325215244310185338804210282841559334950822597673777303838348707536159194520448659642984926619423348824368920684141712832312107149483948390449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 835159890903738453339614675919744386631157944265207772491727158570412943464673083167152719756183382541144122867855745593325683922538437529014485192673623453166155201511423 rfl
  have hInt119 : (3658539351890241951079400549151325215244310185338804210282841559334950822597673777303838348707536159194520448659642984926619423348824368920684141712832312107149483948390449 : Int) * 1099511627776 ≤ (4248055840152 : Int) * 946928832728237060200443674835516115340127540225821148995792183135760644839171471277127624121386682193956441761757380507218929089439878679064022089728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111768941824498606860828998915771728708969595960613376504065024565347701374498388109974904365203299652812318893901634913893245166901441150049536897054376546833844798488576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) / ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2))))) + ((q11EdgeS001G019082F04LogUp - q11EdgeS001G019082F04LogDown) / q11EdgeS001G019082F04LogDown)) + ((q11EdgeS001G019082F04LogK : Rat) * L2.hi))) = N3.frac (4248055840152) 1099511627776 := root129_rup_cert (4248055840152 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G019082F04LogPositive.lo = N3.frac (4248055840085) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G019082F04LogPositive.hi = N3.frac (531006980019) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248055840085 : Int) * 1099511627776 = (4248055840085 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) / ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2))))) + ((q11EdgeS001G019082F04LogK : Rat) * L2.lo))) = q11EdgeS001G019082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248055840152 : Int) * 137438953472 = (531006980019 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G019082F04LogY * q11EdgeS001G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082F04LogY) * q11EdgeS001G019082F04LogP6) / ((1 : Rat) - (q11EdgeS001G019082F04LogY ^ 2))))) + ((q11EdgeS001G019082F04LogUp - q11EdgeS001G019082F04LogDown) / q11EdgeS001G019082F04LogDown)) + ((q11EdgeS001G019082F04LogK : Rat) * L2.hi))) = q11EdgeS001G019082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G019082F04LogValue : QI := ⟨((4248055840085 : Rat) / 1099511627776), ((531006980019 : Rat) / 137438953472)⟩
theorem q11EdgeS001G019082F04LogValue_exact : logI q11EdgeS001G019082F04LogArgument = q11EdgeS001G019082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082F04LogArgument q11EdgeS001G019082F04LogK q11EdgeS001G019082F04LogPositive q11EdgeS001G019082F04LogValue q11EdgeS001G019082F04LogK_exact q11EdgeS001G019082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F04LogArgument = N3.frac (4671355947663325982766312591225780187405961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (4671355947663325982766312591225780187405961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4671355947663325982766312591225780187405960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082F04LogPositive.lo = N3.frac (4248055840085) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G019082F04LogPositive.hi = N3.frac (531006980019) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G019082F04LogValue.lo = N3.frac (4248055840085) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G019082F04LogValue.hi = N3.frac (531006980019) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248055840085 : Int) * 1099511627776 = (4248055840085 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G019082F04LogPositive.lo = q11EdgeS001G019082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (531006980019 : Int) * 137438953472 = (531006980019 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G019082F04LogPositive.hi = q11EdgeS001G019082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082F04AtanMagnitude : Rat := ((2161084891045924497469 : Rat) / 32680902012500000000)
def q11EdgeS001G019082F04AtanReduced : Rat := ((32680902012500000000 : Rat) / 2161084891045924497469)
def q11EdgeS001G019082F04AtanRatio : Rat := ((32680902012500000000 : Rat) / 2161084891045924497469)
def q11EdgeS001G019082F04AtanDown : Rat := ((16627311549 : Rat) / 1099511627776)
def q11EdgeS001G019082F04AtanUp : Rat := ((8313655775 : Rat) / 549755813888)
def q11EdgeS001G019082F04AtanIndex : Nat := 0
theorem q11EdgeS001G019082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082F04AtanArgument = q11EdgeS001G019082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082F04AtanArgument = N3.frac (2161084891045924497469) (32680902012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (0 : Int) * 32680902012500000000 ≤ (2161084891045924497469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161084891045924497469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082F04AtanMagnitude = N3.frac (2161084891045924497469) (32680902012500000000) := rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2161084891045924497469 : Int) * 32680902012500000000 = (2161084891045924497469 : Int) * 32680902012500000000 := rfl
  have hBridge11 : q11EdgeS001G019082F04AtanArgument = q11EdgeS001G019082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082F04AtanMagnitude = q11EdgeS001G019082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G019082F04AtanMagnitude = N3.frac (2161084891045924497469) (32680902012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (1 : Int) * 32680902012500000000 < (2161084891045924497469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2128403989033424497468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2161084891045924497469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2161084891045924497469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32680902012500000000 * (2161084891045924497469 : Int) = (32680902012500000000 : Int) * 1 * (2161084891045924497469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082F04AtanMagnitude) = N3.frac (32680902012500000000) (2161084891045924497469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082F04AtanReduced = N3.frac (32680902012500000000) (2161084891045924497469) := rfl
  have hInt14 : (2161084891045924497469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2161084891045924497469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32680902012500000000 : Int) * 2161084891045924497469 = (32680902012500000000 : Int) * 2161084891045924497469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082F04AtanMagnitude) = q11EdgeS001G019082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082F04AtanIndex_exact : atIdx q11EdgeS001G019082F04AtanReduced = q11EdgeS001G019082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G019082F04AtanReduced = N3.frac (32680902012500000000) (2161084891045924497469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2161084891045924497469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2161084891045924497468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32680902012500000000 : Int) * 8 < (1 : Int) * 2161084891045924497469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1899637674945924497468 rfl
  have hBridge13 : q11EdgeS001G019082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082F04AtanIndex]
theorem q11EdgeS001G019082F04AtanRatio_exact : (q11EdgeS001G019082F04AtanReduced - (q11EdgeS001G019082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082F04AtanReduced * ((q11EdgeS001G019082F04AtanIndex : Rat) / 4)) = q11EdgeS001G019082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G019082F04AtanReduced = N3.frac (32680902012500000000) (2161084891045924497469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2161084891045924497469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2161084891045924497469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32680902012500000000 : Int) * 1 - (0 : Int) * 2161084891045924497469) * (2161084891045924497469 : Int) = (32680902012500000000 : Int) * 2161084891045924497469 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082F04AtanReduced - ((q11EdgeS001G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (32680902012500000000) (2161084891045924497469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2161084891045924497469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32680902012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2161084891045924497469 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082F04AtanReduced * ((q11EdgeS001G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082F04AtanReduced * ((q11EdgeS001G019082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2161084891045924497469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2161084891045924497469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32680902012500000000 : Int) * 1 * (2161084891045924497469 : Int) = (32680902012500000000 : Int) * 2161084891045924497469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082F04AtanReduced - ((q11EdgeS001G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082F04AtanReduced * ((q11EdgeS001G019082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32680902012500000000) (2161084891045924497469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082F04AtanRatio = N3.frac (32680902012500000000) (2161084891045924497469) := rfl
  have hInt35 : (2161084891045924497469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2161084891045924497469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32680902012500000000 : Int) * 2161084891045924497469 = (32680902012500000000 : Int) * 2161084891045924497469 := rfl
  have hBridge38 : ((q11EdgeS001G019082F04AtanReduced - ((q11EdgeS001G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082F04AtanReduced * ((q11EdgeS001G019082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082F04AtanDown_exact : rdn q11EdgeS001G019082F04AtanRatio = q11EdgeS001G019082F04AtanDown := by
  have hBridge1 : q11EdgeS001G019082F04AtanRatio = N3.frac (32680902012500000000) (2161084891045924497469) := rfl
  have hInt2 : 0 < (2161084891045924497469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16627311549 : Int) * 2161084891045924497469 ≤ (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1694522213051675030519 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 < ((16627311549 : Int)+1) * 2161084891045924497469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 466562677994249466949 rfl
  have hBridge5 : (rdn q11EdgeS001G019082F04AtanRatio) = N3.frac (16627311549) 1099511627776 := root129_rdn_cert (16627311549 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16627311549 : Int) * 1099511627776 = (16627311549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082F04AtanRatio) = q11EdgeS001G019082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082F04AtanUp_exact : rup q11EdgeS001G019082F04AtanRatio = q11EdgeS001G019082F04AtanUp := by
  have hBridge1 : q11EdgeS001G019082F04AtanRatio = N3.frac (32680902012500000000) (2161084891045924497469) := rfl
  have hInt2 : 0 < (2161084891045924497469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16627311550 : Int)-1) * 2161084891045924497469 < (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1694522213051675030518 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 ≤ (16627311550 : Int) * 2161084891045924497469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 466562677994249466950 rfl
  have hBridge5 : (rup q11EdgeS001G019082F04AtanRatio) = N3.frac (16627311550) 1099511627776 := root129_rup_cert (16627311550 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082F04AtanUp = N3.frac (8313655775) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16627311550 : Int) * 549755813888 = (8313655775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082F04AtanRatio) = q11EdgeS001G019082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082F04AtanH0 : Rat := ((994090428652217626063118977748805429135484160114276485012094258146588807798408281255356667542733198815661215482049957206117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G019082F04AtanH1 : Rat := ((822242189354881013278887922030828839227804423366750007207735108081775411109924203646800856619608329 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G019082F04AtanH2 : Rat := ((136025004767147374630964382338472810762657202259852020755808369328108670677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G019082F04AtanH3 : Rat := ((16073659033587170745545812723265232371764056559415 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G019082F04AtanH4 : Rat := ((13295695808356793342753327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G019082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082F04AtanP1 : Rat := ((276467489347508779401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G019082F04AtanP2 : Rat := ((76434272666114880413661139938772881918801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G019082F04AtanP3 : Rat := ((21131591464103697172104976761144617111133630430050638303418201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G019082F04AtanP4 : Rat := ((5842198037997996349279530080326540958684384964381636792741978174809085515557277601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G019082F04AtanP5 : Rat := ((1615177823836247746920079369429630642872264386668788551570047593466548178334478087740752224426027497001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G019082F04AtanP6 : Rat := ((446544157805780235849799684778946484800883380993252583292750671795659361718694978820982003843397675576685933787080698076401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G019082F04AtanH6_exact : hsum (-q11EdgeS001G019082F04AtanDown ^ 2) 6 0 = q11EdgeS001G019082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge8 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (-276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082F04AtanH5_exact : hsum (-q11EdgeS001G019082F04AtanDown ^ 2) 5 1 = q11EdgeS001G019082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge8 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (-276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-276467489347508779401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH6)) = q11EdgeS001G019082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F04AtanDown ^ 2) 5 0 q11EdgeS001G019082F04AtanH6 q11EdgeS001G019082F04AtanH5 q11EdgeS001G019082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f8b5d5984923deb9 : q11EdgeS001G019082F04AtanH4 = N3.frac (13295695808356793342753327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanH4_exact : hsum (-q11EdgeS001G019082F04AtanDown ^ 2) 4 2 = q11EdgeS001G019082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge8 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (-276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F04AtanH4 = N3.frac (13295695808356793342753327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f8b5d5984923deb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-276467489347508779401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-276467489347508779401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH5) = N3.frac (-276467489347508779401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-276467489347508779401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295695808356793342753327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH5)) = N3.frac (13295695808356793342753327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295695808356793342753327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295695808356793342753327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH5)) = q11EdgeS001G019082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F04AtanDown ^ 2) 4 1 q11EdgeS001G019082F04AtanH5 q11EdgeS001G019082F04AtanH4 q11EdgeS001G019082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cc7fdd2a2dc919e3 : q11EdgeS001G019082F04AtanH3 = N3.frac (16073659033587170745545812723265232371764056559415) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanH3_exact : hsum (-q11EdgeS001G019082F04AtanDown ^ 2) 3 3 = q11EdgeS001G019082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge8 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (-276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F04AtanH3 = N3.frac (16073659033587170745545812723265232371764056559415) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc7fdd2a2dc919e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F04AtanH4 = N3.frac (13295695808356793342753327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f8b5d5984923deb9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-276467489347508779401 : Int) * (13295695808356793342753327 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-408425293251622099245776659125834921600201903 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH4) = N3.frac (-408425293251622099245776659125834921600201903) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-408425293251622099245776659125834921600201903 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073659033587170745545812723265232371764056559415 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH4)) = N3.frac (16073659033587170745545812723265232371764056559415) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073659033587170745545812723265232371764056559415 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073659033587170745545812723265232371764056559415 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH4)) = q11EdgeS001G019082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F04AtanDown ^ 2) 3 2 q11EdgeS001G019082F04AtanH4 q11EdgeS001G019082F04AtanH3 q11EdgeS001G019082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8db230584149baea : q11EdgeS001G019082F04AtanH2 = N3.frac (136025004767147374630964382338472810762657202259852020755808369328108670677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanH2_exact : hsum (-q11EdgeS001G019082F04AtanDown ^ 2) 2 4 = q11EdgeS001G019082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge8 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (-276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F04AtanH2 = N3.frac (136025004767147374630964382338472810762657202259852020755808369328108670677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8db230584149baea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F04AtanH3 = N3.frac (16073659033587170745545812723265232371764056559415) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc7fdd2a2dc919e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-276467489347508779401 : Int) * (16073659033587170745545812723265232371764056559415 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-4443844157643749389905043746382991211811559914127803911061634284610415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH3) = N3.frac (-4443844157643749389905043746382991211811559914127803911061634284610415) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-4443844157643749389905043746382991211811559914127803911061634284610415 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136025004767147374630964382338472810762657202259852020755808369328108670677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH3)) = N3.frac (136025004767147374630964382338472810762657202259852020755808369328108670677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136025004767147374630964382338472810762657202259852020755808369328108670677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136025004767147374630964382338472810762657202259852020755808369328108670677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH3)) = q11EdgeS001G019082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F04AtanDown ^ 2) 2 3 q11EdgeS001G019082F04AtanH3 q11EdgeS001G019082F04AtanH2 q11EdgeS001G019082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ad56ec7b608a8ee : q11EdgeS001G019082F04AtanH1 = N3.frac (822242189354881013278887922030828839227804423366750007207735108081775411109924203646800856619608329) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanH1_exact : hsum (-q11EdgeS001G019082F04AtanDown ^ 2) 1 5 = q11EdgeS001G019082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge8 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (-276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F04AtanH1 = N3.frac (822242189354881013278887922030828839227804423366750007207735108081775411109924203646800856619608329) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ad56ec7b608a8ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F04AtanH2 = N3.frac (136025004767147374630964382338472810762657202259852020755808369328108670677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8db230584149baea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-276467489347508779401 : Int) * (136025004767147374630964382338472810762657202259852020755808369328108670677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-37606491556456147731811614816241631412272580187103073958636976593061105207469370679848950324477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH2) = N3.frac (-37606491556456147731811614816241631412272580187103073958636976593061105207469370679848950324477) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-37606491556456147731811614816241631412272580187103073958636976593061105207469370679848950324477 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822242189354881013278887922030828839227804423366750007207735108081775411109924203646800856619608329 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH2)) = N3.frac (822242189354881013278887922030828839227804423366750007207735108081775411109924203646800856619608329) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822242189354881013278887922030828839227804423366750007207735108081775411109924203646800856619608329 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822242189354881013278887922030828839227804423366750007207735108081775411109924203646800856619608329 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH2)) = q11EdgeS001G019082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F04AtanDown ^ 2) 1 4 q11EdgeS001G019082F04AtanH2 q11EdgeS001G019082F04AtanH1 q11EdgeS001G019082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_981879d86f7668af : q11EdgeS001G019082F04AtanH0 = N3.frac (994090428652217626063118977748805429135484160114276485012094258146588807798408281255356667542733198815661215482049957206117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanH0_exact : hsum (-q11EdgeS001G019082F04AtanDown ^ 2) 0 6 = q11EdgeS001G019082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge8 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (-276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F04AtanH0 = N3.frac (994090428652217626063118977748805429135484160114276485012094258146588807798408281255356667542733198815661215482049957206117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_981879d86f7668af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F04AtanH1 = N3.frac (822242189354881013278887922030828839227804423366750007207735108081775411109924203646800856619608329) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ad56ec7b608a8ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-276467489347508779401 : Int) * (822242189354881013278887922030828839227804423366750007207735108081775411109924203646800856619608329 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-75774411242180954409903472354142481452570124974567427709594121560526678075578677056793470119866287161505727457827743643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH1) = N3.frac (-75774411242180954409903472354142481452570124974567427709594121560526678075578677056793470119866287161505727457827743643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-75774411242180954409903472354142481452570124974567427709594121560526678075578677056793470119866287161505727457827743643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994090428652217626063118977748805429135484160114276485012094258146588807798408281255356667542733198815661215482049957206117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH1)) = N3.frac (994090428652217626063118977748805429135484160114276485012094258146588807798408281255356667542733198815661215482049957206117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994090428652217626063118977748805429135484160114276485012094258146588807798408281255356667542733198815661215482049957206117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994090428652217626063118977748805429135484160114276485012094258146588807798408281255356667542733198815661215482049957206117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082F04AtanDown ^ 2)) * q11EdgeS001G019082F04AtanH1)) = q11EdgeS001G019082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F04AtanDown ^ 2) 0 5 q11EdgeS001G019082F04AtanH1 q11EdgeS001G019082F04AtanH0 q11EdgeS001G019082F04AtanH1_exact hBridge33
theorem q11EdgeS001G019082F04AtanP0_exact : (q11EdgeS001G019082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G019082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2945cc127c187af9 : q11EdgeS001G019082F04AtanP1 = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanP1_exact : (q11EdgeS001G019082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G019082F04AtanP1 = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2945cc127c187af9
  have hBridge2 : q11EdgeS001G019082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge10 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (276467489347508779401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F04AtanP0 * (q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276467489347508779401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (276467489347508779401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F04AtanP0 * (q11EdgeS001G019082F04AtanDown ^ 2)) = q11EdgeS001G019082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04AtanDown ^ 2) 0 q11EdgeS001G019082F04AtanP0 q11EdgeS001G019082F04AtanP1 q11EdgeS001G019082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c3475f9b27dceb1f : q11EdgeS001G019082F04AtanP2 = N3.frac (76434272666114880413661139938772881918801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanP2_exact : (q11EdgeS001G019082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G019082F04AtanP2 = N3.frac (76434272666114880413661139938772881918801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c3475f9b27dceb1f
  have hBridge2 : q11EdgeS001G019082F04AtanP1 = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2945cc127c187af9
  have hBridge3 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge10 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276467489347508779401 : Int) * (276467489347508779401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (76434272666114880413661139938772881918801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F04AtanP1 * (q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (76434272666114880413661139938772881918801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76434272666114880413661139938772881918801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (76434272666114880413661139938772881918801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F04AtanP1 * (q11EdgeS001G019082F04AtanDown ^ 2)) = q11EdgeS001G019082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04AtanDown ^ 2) 1 q11EdgeS001G019082F04AtanP1 q11EdgeS001G019082F04AtanP2 q11EdgeS001G019082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_50730e6951285b5e : q11EdgeS001G019082F04AtanP3 = N3.frac (21131591464103697172104976761144617111133630430050638303418201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanP3_exact : (q11EdgeS001G019082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G019082F04AtanP3 = N3.frac (21131591464103697172104976761144617111133630430050638303418201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50730e6951285b5e
  have hBridge2 : q11EdgeS001G019082F04AtanP2 = N3.frac (76434272666114880413661139938772881918801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c3475f9b27dceb1f
  have hBridge3 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge10 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76434272666114880413661139938772881918801 : Int) * (276467489347508779401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21131591464103697172104976761144617111133630430050638303418201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F04AtanP2 * (q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (21131591464103697172104976761144617111133630430050638303418201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21131591464103697172104976761144617111133630430050638303418201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21131591464103697172104976761144617111133630430050638303418201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F04AtanP2 * (q11EdgeS001G019082F04AtanDown ^ 2)) = q11EdgeS001G019082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04AtanDown ^ 2) 2 q11EdgeS001G019082F04AtanP2 q11EdgeS001G019082F04AtanP3 q11EdgeS001G019082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b03982983d5d0a4 : q11EdgeS001G019082F04AtanP4 = N3.frac (5842198037997996349279530080326540958684384964381636792741978174809085515557277601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanP4_exact : (q11EdgeS001G019082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G019082F04AtanP4 = N3.frac (5842198037997996349279530080326540958684384964381636792741978174809085515557277601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b03982983d5d0a4
  have hBridge2 : q11EdgeS001G019082F04AtanP3 = N3.frac (21131591464103697172104976761144617111133630430050638303418201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50730e6951285b5e
  have hBridge3 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge10 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21131591464103697172104976761144617111133630430050638303418201 : Int) * (276467489347508779401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5842198037997996349279530080326540958684384964381636792741978174809085515557277601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F04AtanP3 * (q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (5842198037997996349279530080326540958684384964381636792741978174809085515557277601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5842198037997996349279530080326540958684384964381636792741978174809085515557277601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5842198037997996349279530080326540958684384964381636792741978174809085515557277601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F04AtanP3 * (q11EdgeS001G019082F04AtanDown ^ 2)) = q11EdgeS001G019082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04AtanDown ^ 2) 3 q11EdgeS001G019082F04AtanP3 q11EdgeS001G019082F04AtanP4 q11EdgeS001G019082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ca618643f1c6b999 : q11EdgeS001G019082F04AtanP5 = N3.frac (1615177823836247746920079369429630642872264386668788551570047593466548178334478087740752224426027497001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanP5_exact : (q11EdgeS001G019082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G019082F04AtanP5 = N3.frac (1615177823836247746920079369429630642872264386668788551570047593466548178334478087740752224426027497001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca618643f1c6b999
  have hBridge2 : q11EdgeS001G019082F04AtanP4 = N3.frac (5842198037997996349279530080326540958684384964381636792741978174809085515557277601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b03982983d5d0a4
  have hBridge3 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge10 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5842198037997996349279530080326540958684384964381636792741978174809085515557277601 : Int) * (276467489347508779401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1615177823836247746920079369429630642872264386668788551570047593466548178334478087740752224426027497001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F04AtanP4 * (q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (1615177823836247746920079369429630642872264386668788551570047593466548178334478087740752224426027497001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1615177823836247746920079369429630642872264386668788551570047593466548178334478087740752224426027497001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1615177823836247746920079369429630642872264386668788551570047593466548178334478087740752224426027497001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F04AtanP4 * (q11EdgeS001G019082F04AtanDown ^ 2)) = q11EdgeS001G019082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04AtanDown ^ 2) 4 q11EdgeS001G019082F04AtanP4 q11EdgeS001G019082F04AtanP5 q11EdgeS001G019082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1d661e41f06eefbb : q11EdgeS001G019082F04AtanP6 = N3.frac (446544157805780235849799684778946484800883380993252583292750671795659361718694978820982003843397675576685933787080698076401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanP6_exact : (q11EdgeS001G019082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G019082F04AtanP6 = N3.frac (446544157805780235849799684778946484800883380993252583292750671795659361718694978820982003843397675576685933787080698076401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d661e41f06eefbb
  have hBridge2 : q11EdgeS001G019082F04AtanP5 = N3.frac (1615177823836247746920079369429630642872264386668788551570047593466548178334478087740752224426027497001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca618643f1c6b999
  have hBridge3 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16627311549 : Int) * (16627311549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276467489347508779401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F04AtanDown ^ 2) = (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanDown) := pow_two q11EdgeS001G019082F04AtanDown
  have hBridge10 : (q11EdgeS001G019082F04AtanDown ^ 2) = N3.frac (276467489347508779401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1615177823836247746920079369429630642872264386668788551570047593466548178334478087740752224426027497001 : Int) * (276467489347508779401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (446544157805780235849799684778946484800883380993252583292750671795659361718694978820982003843397675576685933787080698076401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F04AtanP5 * (q11EdgeS001G019082F04AtanDown ^ 2)) = N3.frac (446544157805780235849799684778946484800883380993252583292750671795659361718694978820982003843397675576685933787080698076401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446544157805780235849799684778946484800883380993252583292750671795659361718694978820982003843397675576685933787080698076401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (446544157805780235849799684778946484800883380993252583292750671795659361718694978820982003843397675576685933787080698076401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F04AtanP5 * (q11EdgeS001G019082F04AtanDown ^ 2)) = q11EdgeS001G019082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F04AtanDown ^ 2) 5 q11EdgeS001G019082F04AtanP5 q11EdgeS001G019082F04AtanP6 q11EdgeS001G019082F04AtanP5_exact hBridge19
def q11EdgeS001G019082F04AtanSeries : QI := ⟨((259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739 : Rat) / (5005 * 2 ^ 520)), ((259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G019082F04AtanShifted : QI := ⟨((259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739 : Rat) / (5005 * 2 ^ 520)), ((259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G019082F04AtanPositive : QI := ⟨((509742435648716796729177755074607979770039853022632233556067461695043970342842080087081492214503616124986356130437131705712795109167203607997141051930275957168679622926812423 : Rat) / (95462799072265625 * 2 ^ 520)), ((509742435649014807585429148182187210260544136872801153571748710406966081030103957871178701050621926067644960462527088452874777026596734023763606805497338550653841071004826361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G019082F04AtanValue : QI := ⟨((855241390973 : Rat) / 549755813888), ((427620695487 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_99017a7a21712a44 : q11EdgeS001G019082F04AtanSeries.lo = N3.frac (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7afbb12fd5efcb2 : q11EdgeS001G019082F04AtanSeries.hi = N3.frac (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanSeries_exact : atser q11EdgeS001G019082F04AtanRatio = q11EdgeS001G019082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082F04AtanRatio q11EdgeS001G019082F04AtanDown q11EdgeS001G019082F04AtanUp q11EdgeS001G019082F04AtanH0 q11EdgeS001G019082F04AtanP6 q11EdgeS001G019082F04AtanSeries
    q11EdgeS001G019082F04AtanDown_exact q11EdgeS001G019082F04AtanUp_exact q11EdgeS001G019082F04AtanH0_exact q11EdgeS001G019082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F04AtanDown = N3.frac (16627311549) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082F04AtanUp = N3.frac (8313655775) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G019082F04AtanH0 = N3.frac (994090428652217626063118977748805429135484160114276485012094258146588807798408281255356667542733198815661215482049957206117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_981879d86f7668af
  have hBridge7 : q11EdgeS001G019082F04AtanP6 = N3.frac (446544157805780235849799684778946484800883380993252583292750671795659361718694978820982003843397675576685933787080698076401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d661e41f06eefbb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16627311549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16627311549 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16627311549 : Int) * (994090428652217626063118977748805429135484160114276485012094258146588807798408281255356667542733198815661215482049957206117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (16529051265079378638300661581683786532818336861174674559020720263157363418860615278734432136347441167693356850256066855648224967545233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanH0) = N3.frac (16529051265079378638300661581683786532818336861174674559020720263157363418860615278734432136347441167693356850256066855648224967545233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16627311549 : Int) * (446544157805780235849799684778946484800883380993252583292750671795659361718694978820982003843397675576685933787080698076401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7424828832222528214501318128061536398782681206191275769257637693125475473175225510558424476026488558515985262003776198120724431655149 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanP6) = N3.frac (7424828832222528214501318128061536398782681206191275769257637693125475473175225510558424476026488558515985262003776198120724431655149) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7424828832222528214501318128061536398782681206191275769257637693125475473175225510558424476026488558515985262003776198120724431655149 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7424828832222528214501318128061536398782681206191275769257637693125475473175225510558424476026488558515985262003776198120724431655149 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanP6) / (13 : Rat)) = N3.frac (7424828832222528214501318128061536398782681206191275769257637693125475473175225510558424476026488558515985262003776198120724431655149) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((16529051265079378638300661581683786532818336861174674559020720263157363418860615278734432136347441167693356850256066855648224967545233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7424828832222528214501318128061536398782681206191275769257637693125475473175225510558424476026488558515985262003776198120724431655149 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanH0) - ((q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanP6) / (13 : Rat))) = N3.frac (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((16529051265079378638300661581683786532818336861174674559020720263157363418860615278734432136347441167693356850256066855648224967545233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7424828832222528214501318128061536398782681206191275769257637693125475473175225510558424476026488558515985262003776198120724431655149 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (259771159025148043754659942440314980956571914599507222257989018087346612735584743850652923183705211607697709390132560242040711888351733551652703133320125199469 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanH0) + ((q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanP6) / (13 : Rat))) = N3.frac (259771159025148043754659942440314980956571914599507222257989018087346612735584743850652923183705211607697709390132560242040711888351733551652703133320125199469) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8313655775 : Int) * 1099511627776 - (16627311549 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G019082F04AtanUp - q11EdgeS001G019082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((259771159025148043754659942440314980956571914599507222257989018087346612735584743850652923183705211607697709390132560242040711888351733551652703133320125199469 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanH0) + ((q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G019082F04AtanUp - q11EdgeS001G019082F04AtanDown)) = N3.frac (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082F04AtanSeries.lo = N3.frac (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99017a7a21712a44
  have hBridge52 : q11EdgeS001G019082F04AtanSeries.hi = N3.frac (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7afbb12fd5efcb2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanH0) - ((q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanP6) / (13 : Rat))) = q11EdgeS001G019082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanH0) + ((q11EdgeS001G019082F04AtanDown * q11EdgeS001G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G019082F04AtanUp - q11EdgeS001G019082F04AtanDown)) = q11EdgeS001G019082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c1c125319f16c36b : q11EdgeS001G019082F04AtanShifted.lo = N3.frac (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f64fc41c66aa60c : q11EdgeS001G019082F04AtanShifted.hi = N3.frac (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanShifted_exact : atanS q11EdgeS001G019082F04AtanReduced = q11EdgeS001G019082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082F04AtanReduced q11EdgeS001G019082F04AtanRatio q11EdgeS001G019082F04AtanIndex q11EdgeS001G019082F04AtanSeries q11EdgeS001G019082F04AtanShifted
    q11EdgeS001G019082F04AtanIndex_exact q11EdgeS001G019082F04AtanRatio_exact q11EdgeS001G019082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F04AtanSeries.lo = N3.frac (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99017a7a21712a44
  have hBridge5 : q11EdgeS001G019082F04AtanSeries.hi = N3.frac (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7afbb12fd5efcb2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082F04AtanSeries.lo) = N3.frac (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082F04AtanSeries.hi) = N3.frac (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082F04AtanShifted.lo = N3.frac (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1c125319f16c36b
  have hBridge17 : q11EdgeS001G019082F04AtanShifted.hi = N3.frac (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f64fc41c66aa60c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082F04AtanSeries.lo) = q11EdgeS001G019082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082F04AtanSeries.hi) = q11EdgeS001G019082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d880ea42da5bc358 : q11EdgeS001G019082F04AtanPositive.lo = N3.frac (509742435648716796729177755074607979770039853022632233556067461695043970342842080087081492214503616124986356130437131705712795109167203607997141051930275957168679622926812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55bd6ccac60946fb : q11EdgeS001G019082F04AtanPositive.hi = N3.frac (509742435649014807585429148182187210260544136872801153571748710406966081030103957871178701050621926067644960462527088452874777026596734023763606805497338550653841071004826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F04AtanPositive_exact : atanP q11EdgeS001G019082F04AtanMagnitude = q11EdgeS001G019082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082F04AtanMagnitude q11EdgeS001G019082F04AtanReduced q11EdgeS001G019082F04AtanShifted q11EdgeS001G019082F04AtanPositive
    q11EdgeS001G019082F04AtanReduced_exact q11EdgeS001G019082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F04AtanMagnitude = N3.frac (2161084891045924497469) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (1 : Int) * 32680902012500000000 < (2161084891045924497469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2128403989033424497468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082F04AtanShifted.lo = N3.frac (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1c125319f16c36b
  have hBridge24 : q11EdgeS001G019082F04AtanShifted.hi = N3.frac (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f64fc41c66aa60c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (259771159040772395248991483558379875091686711959778955962027198697396693318509729403445850112407343653530486705787494032303352035943450669927541001278107530349 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509742435648716796729177755074607979770039853022632233556067461695043970342842080087081492214503616124986356130437131705712795109167203607997141051930275957168679622926812423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082F04AtanShifted.hi) = N3.frac (509742435648716796729177755074607979770039853022632233556067461695043970342842080087081492214503616124986356130437131705712795109167203607997141051930275957168679622926812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (259771159025148043754654225322114169609846748584548614874961955422817845453242415469629216567590866684054579403286019845850654579699990643980150175507750734739 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509742435649014807585429148182187210260544136872801153571748710406966081030103957871178701050621926067644960462527088452874777026596734023763606805497338550653841071004826361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082F04AtanShifted.lo) = N3.frac (509742435649014807585429148182187210260544136872801153571748710406966081030103957871178701050621926067644960462527088452874777026596734023763606805497338550653841071004826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082F04AtanPositive.lo = N3.frac (509742435648716796729177755074607979770039853022632233556067461695043970342842080087081492214503616124986356130437131705712795109167203607997141051930275957168679622926812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d880ea42da5bc358
  have hBridge46 : q11EdgeS001G019082F04AtanPositive.hi = N3.frac (509742435649014807585429148182187210260544136872801153571748710406966081030103957871178701050621926067644960462527088452874777026596734023763606805497338550653841071004826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55bd6ccac60946fb
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (509742435648716796729177755074607979770039853022632233556067461695043970342842080087081492214503616124986356130437131705712795109167203607997141051930275957168679622926812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509742435648716796729177755074607979770039853022632233556067461695043970342842080087081492214503616124986356130437131705712795109167203607997141051930275957168679622926812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082F04AtanShifted.hi) = q11EdgeS001G019082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (509742435649014807585429148182187210260544136872801153571748710406966081030103957871178701050621926067644960462527088452874777026596734023763606805497338550653841071004826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509742435649014807585429148182187210260544136872801153571748710406966081030103957871178701050621926067644960462527088452874777026596734023763606805497338550653841071004826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082F04AtanShifted.lo) = q11EdgeS001G019082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082F04AtanValue_exact : atanI q11EdgeS001G019082F04AtanArgument = q11EdgeS001G019082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082F04AtanArgument q11EdgeS001G019082F04AtanMagnitude q11EdgeS001G019082F04AtanPositive q11EdgeS001G019082F04AtanValue
    q11EdgeS001G019082F04AtanMagnitude_exact q11EdgeS001G019082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F04AtanArgument = N3.frac (2161084891045924497469) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (0 : Int) * 32680902012500000000 ≤ (2161084891045924497469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161084891045924497469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082F04AtanPositive.lo = N3.frac (509742435648716796729177755074607979770039853022632233556067461695043970342842080087081492214503616124986356130437131705712795109167203607997141051930275957168679622926812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d880ea42da5bc358
  have hBridge10 : q11EdgeS001G019082F04AtanPositive.hi = N3.frac (509742435649014807585429148182187210260544136872801153571748710406966081030103957871178701050621926067644960462527088452874777026596734023763606805497338550653841071004826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55bd6ccac60946fb
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1710482781946 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (509742435648716796729177755074607979770039853022632233556067461695043970342842080087081492214503616124986356130437131705712795109167203607997141051930275957168679622926812423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 274443609279558139027781685604529713945251153664907544711443054858223912563669143719129800260165917581424410054343546701149465237698164245527313739421218808901416527748661248 rfl
  have hInt13 : (509742435648716796729177755074607979770039853022632233556067461695043970342842080087081492214503616124986356130437131705712795109167203607997141051930275957168679622926812423 : Int) * 1099511627776 < ((1710482781946 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53222790570845662160538603047912961191634715144003240715834411088199080456438779224685535981657088549379347026825216406873182142544963599110871872275318791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G019082F04AtanPositive.lo) = N3.frac (1710482781946) 1099511627776 := root129_rdn_cert (1710482781946 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1710482781948 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (509742435649014807585429148182187210260544136872801153571748710406966081030103957871178701050621926067644960462527088452874777026596734023763606805497338550653841071004826361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 274443611081043119021568196455943086008743023861633976089948808388754230326655194793967850388990181679174268106679589968347431068143851779968598669474717887319828135344603135 rfl
  have hInt17 : (509742435649014807585429148182187210260544136872801153571748710406966081030103957871178701050621926067644960462527088452874777026596734023763606805497338550653841071004826361 : Int) * 1099511627776 ≤ (1710482781948 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53222788769360682166752092196499589128142844947276809337328657557668762693452728149847485852832824451629488974489173139675216312099276064669586942221819712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G019082F04AtanPositive.hi) = N3.frac (1710482781948) 1099511627776 := root129_rup_cert (1710482781948 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082F04AtanValue.lo = N3.frac (855241390973) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G019082F04AtanValue.hi = N3.frac (427620695487) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710482781946 : Int) * 549755813888 = (855241390973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082F04AtanPositive.lo) = q11EdgeS001G019082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710482781948 : Int) * 274877906944 = (427620695487 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082F04AtanPositive.hi) = q11EdgeS001G019082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082F04 : EV := ⟨⟨((906097024789 : Rat) / 137438953472), ((453048512409 : Rat) / 68719476736)⟩, ⟨((4248055840085 : Rat) / 2199023255552), ((531006980019 : Rat) / 274877906944)⟩, ⟨((855241390973 : Rat) / 549755813888), ((427620695487 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G019082F04AtU_exact : edge q11EdgeS001G019082F04U q11EdgeS001G019082Y = q11EdgeS001G019082F04 := by
  refine q11Edge082_exact q11EdgeS001G019082F04U q11EdgeS001G019082Y q11EdgeS001G019082F04LogArgument q11EdgeS001G019082F04AtanArgument q11EdgeS001G019082F04LogValue q11EdgeS001G019082F04AtanValue q11EdgeS001G019082F04
    q11EdgeS001G019082F04LogArgument_exact q11EdgeS001G019082F04AtanArgument_exact q11EdgeS001G019082F04LogValue_exact q11EdgeS001G019082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F04U = N3.frac (2161084891045924497469) (313151729055571405000) := rfl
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
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (2161084891045924497469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161084891045924497469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082F04LogValue.lo = N3.frac (4248055840085) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G019082F04LogValue.hi = N3.frac (531006980019) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248055840085 : Int) * (2199023255552 : Int) = (4248055840085 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.lo) = N3.frac (4248055840085) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (531006980019 : Int) * (274877906944 : Int) = (531006980019 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.hi) = N3.frac (531006980019) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082F04AtanValue.lo = N3.frac (855241390973) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G019082F04AtanValue.hi = N3.frac (427620695487) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248055840085 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049032584533 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049032584533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2161084891045924497469 : Int) * (2049032584533 : Int) * (688627934709520461346698690560000 : Int) = (4428133359695047382645284287046977 : Int) * 313151729055571405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.lo) - (1 : Rat))) = N3.frac (4428133359695047382645284287046977) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075981147983625720854216704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (855241390973 : Int) * (1075981147983625720854216704 : Int) = (174687875596392593957265625 : Int) * 62630345811114281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082F04AtanValue.lo) = N3.frac (174687875596392593957265625) (1075981147983625720854216704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075981147983625720854216704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688627934709520461346698690560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4428133359695047382645284287046977 : Int) * 1075981147983625720854216704 + (174687875596392593957265625 : Int) * 688627934709520461346698690560000) * (688627934709520461346698690560000 : Int) = (4539933600076738642777934287046977 : Int) * 688627934709520461346698690560000 * 1075981147983625720854216704 := rfl
  have hBridge57 : ((q11EdgeS001G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F04AtanValue.lo)) = N3.frac (4539933600076738642777934287046977) (688627934709520461346698690560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((531006980019 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (256129073075 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.hi) - (1 : Rat)) = N3.frac (256129073075) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3443139673547602306733493452800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2161084891045924497469 : Int) * (256129073075 : Int) * (3443139673547602306733493452800 : Int) = (22140666799199200351726806141887 : Int) * 313151729055571405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.hi) - (1 : Rat))) = N3.frac (22140666799199200351726806141887) (3443139673547602306733493452800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537990573991812860427108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (427620695487 : Int) * (537990573991812860427108352 : Int) = (87343937798298424797421875 : Int) * 62630345811114281 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082F04AtanValue.hi) = N3.frac (87343937798298424797421875) (537990573991812860427108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3443139673547602306733493452800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537990573991812860427108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3443139673547602306733493452800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((22140666799199200351726806141887 : Int) * 537990573991812860427108352 + (87343937798298424797421875 : Int) * 3443139673547602306733493452800) * (3443139673547602306733493452800 : Int) = (22699668001108310270430306141887 : Int) * 3443139673547602306733493452800 * 537990573991812860427108352 := rfl
  have hBridge77 : ((q11EdgeS001G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F04AtanValue.hi)) = N3.frac (22699668001108310270430306141887) (3443139673547602306733493452800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688627934709520461346698690560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7248776198312 : Int) * 688627934709520461346698690560000 ≤ (4539933600076738642777934287046977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208823800788636496518431115313152 rfl
  have hInt80 : (4539933600076738642777934287046977 : Int) * 1099511627776 < ((7248776198312 : Int)+1) * 688627934709520461346698690560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479804133920883964828267575246847 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F04AtanValue.lo))) = N3.frac (7248776198312) 1099511627776 := root129_rdn_cert (7248776198312 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3443139673547602306733493452800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7248776198544 : Int)-1) * 3443139673547602306733493452800 < (22699668001108310270430306141887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2403733765694143426422386982911 rfl
  have hInt84 : (22699668001108310270430306141887 : Int) * 1099511627776 ≤ (7248776198544 : Int) * 3443139673547602306733493452800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1039405907853458880311106469888 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F04AtanValue.hi))) = N3.frac (7248776198544) 1099511627776 := root129_rup_cert (7248776198544 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082F04.g.lo = N3.frac (906097024789) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7248776198312 : Int) * 137438953472 = (906097024789 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F04AtanValue.lo))) = q11EdgeS001G019082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082F04.g.hi = N3.frac (453048512409) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7248776198544 : Int) * 68719476736 = (453048512409 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F04AtanValue.hi))) = q11EdgeS001G019082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082F04.l.lo = N3.frac (4248055840085) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248055840085 : Int) * 2199023255552 = (4248055840085 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.lo) = q11EdgeS001G019082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082F04.l.hi = N3.frac (531006980019) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (531006980019 : Int) * 274877906944 = (531006980019 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F04LogValue.hi) = q11EdgeS001G019082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082F04.a.lo = N3.frac (855241390973) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855241390973 : Int) * 549755813888 = (855241390973 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G019082F04AtanValue.lo = q11EdgeS001G019082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082F04.a.hi = N3.frac (427620695487) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427620695487 : Int) * 274877906944 = (427620695487 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G019082F04AtanValue.hi = q11EdgeS001G019082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082F04_exact : edge (q11EdgeS001G019082X + frequencyEdge 4) q11EdgeS001G019082Y = q11EdgeS001G019082F04 := by
  rw [q11EdgeS001G019082F04U_exact]
  exact q11EdgeS001G019082F04AtU_exact

end Li2Lean.P0.Q11Data
end
