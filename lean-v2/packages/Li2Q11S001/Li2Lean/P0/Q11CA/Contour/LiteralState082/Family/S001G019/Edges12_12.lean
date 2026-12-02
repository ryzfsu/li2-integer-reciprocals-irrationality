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
def q11EdgeS001G019082F03U : Rat := ((1847933161990353092469 : Rat) / 313151729055571405000)
def q11EdgeS001G019082F03LogArgument : Rat := ((3415925012540015189875684426780911664515961 : Rat) / 98064005410494004120506671053674025000000)
def q11EdgeS001G019082F03AtanArgument : Rat := ((1847933161990353092469 : Rat) / 32680902012500000000)
theorem q11EdgeS001G019082F03U_exact : q11EdgeS001G019082X + frequencyEdge 3 = q11EdgeS001G019082F03U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 2 + (7 : Int) * 313151729055571405000) * (313151729055571405000 : Int) = (1847933161990353092469 : Int) * 313151729055571405000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G019082X + frequencyEdge 3) = N3.frac (1847933161990353092469) (313151729055571405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082F03U = N3.frac (1847933161990353092469) (313151729055571405000) := rfl
  have hInt9 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1847933161990353092469 : Int) * 313151729055571405000 = (1847933161990353092469 : Int) * 313151729055571405000 := rfl
  have hBridge12 : (q11EdgeS001G019082X + frequencyEdge 3) = q11EdgeS001G019082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082F03LogArgument_exact : q11EdgeS001G019082F03U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082F03LogArgument := by
  have hBridge1 : q11EdgeS001G019082F03U = N3.frac (1847933161990353092469) (313151729055571405000) := rfl
  have hInt2 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847933161990353092469 : Int) * (1847933161990353092469 : Int) * (98064005410494004120506671053674025000000 : Int) = (3414856971183664563325528176780911664515961 : Int) * 313151729055571405000 * 313151729055571405000 := rfl
  have hBridge6 : (q11EdgeS001G019082F03U * q11EdgeS001G019082F03U) = N3.frac (3414856971183664563325528176780911664515961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03U ^ 2) = (q11EdgeS001G019082F03U * q11EdgeS001G019082F03U) := pow_two q11EdgeS001G019082F03U
  have hBridge8 : (q11EdgeS001G019082F03U ^ 2) = N3.frac (3414856971183664563325528176780911664515961) (98064005410494004120506671053674025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3414856971183664563325528176780911664515961 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 98064005410494004120506671053674025000000) * (98064005410494004120506671053674025000000 : Int) = (3415925012540015189875684426780911664515961 : Int) * 98064005410494004120506671053674025000000 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082F03U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (3415925012540015189875684426780911664515961) (98064005410494004120506671053674025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082F03LogArgument = N3.frac (3415925012540015189875684426780911664515961) (98064005410494004120506671053674025000000) := rfl
  have hInt23 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3415925012540015189875684426780911664515961 : Int) * 98064005410494004120506671053674025000000 = (3415925012540015189875684426780911664515961 : Int) * 98064005410494004120506671053674025000000 := rfl
  have hBridge26 : ((q11EdgeS001G019082F03U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082F03AtanArgument_exact : q11EdgeS001G019082F03U / q11EdgeS001G019082Y = q11EdgeS001G019082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G019082F03U = N3.frac (1847933161990353092469) (313151729055571405000) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1847933161990353092469 : Int) * 62630345811114281 * (32680902012500000000 : Int) = (1847933161990353092469 : Int) * 313151729055571405000 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082F03U / q11EdgeS001G019082Y) = N3.frac (1847933161990353092469) (32680902012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082F03AtanArgument = N3.frac (1847933161990353092469) (32680902012500000000) := rfl
  have hInt10 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1847933161990353092469 : Int) * 32680902012500000000 = (1847933161990353092469 : Int) * 32680902012500000000 := rfl
  have hBridge13 : (q11EdgeS001G019082F03U / q11EdgeS001G019082Y) = q11EdgeS001G019082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082F03LogK : Int := 5
def q11EdgeS001G019082F03LogDown : Rat := ((1196874319219 : Rat) / 1099511627776)
def q11EdgeS001G019082F03LogUp : Rat := ((299218579805 : Rat) / 274877906944)
def q11EdgeS001G019082F03LogY : Rat := ((97362691443 : Rat) / 2296385946995)
theorem q11EdgeS001G019082F03LogK_exact : logRed q11EdgeS001G019082F03LogArgument = q11EdgeS001G019082F03LogK := by
  have hBridge1 : q11EdgeS001G019082F03LogArgument = N3.frac (3415925012540015189875684426780911664515961) (98064005410494004120506671053674025000000) := rfl
  have hInt2 : (98064005410494004120506671053674025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23792476702983221243754848821906306570359 : Int) * 3415925012540015189875684426780911664515961 + (828778265172705017385894808384853066186629 : Int) * 98064005410494004120506671053674025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082F03LogArgument.num = (3415925012540015189875684426780911664515961 : Int) ∧ q11EdgeS001G019082F03LogArgument.den = (98064005410494004120506671053674025000000 : Nat) := N3.canonical hInt2 (-23792476702983221243754848821906306570359) (828778265172705017385894808384853066186629) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3415925012540015189875684426780911664515961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3415925012540015189875684426780911664515961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3415925012540015189875684426780911664515961 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3415925012540015189875684426780911664515961 : Int) * 1 * (3138048173135808131856213473717568800000000 : Int) = (3415925012540015189875684426780911664515961 : Int) * 98064005410494004120506671053674025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082F03LogArgument / pow2z (5 : Int)) = N3.frac (3415925012540015189875684426780911664515961) (3138048173135808131856213473717568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3138048173135808131856213473717568800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3138048173135808131856213473717568799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3415925012540015189875684426780911664515961 : Int) * 3 ≤ (4 : Int) * 3138048173135808131856213473717568800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2304417654923186957797800614527540206452117 rfl
  have hBridge42 : (q11EdgeS001G019082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3138048173135808131856213473717568800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3138048173135808131856213473717568799999999 rfl
  have hInt45 : (2 : Int) * 3138048173135808131856213473717568800000000 ≤ (3415925012540015189875684426780911664515961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3971678691348429305914626332907597393547883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G019082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G019082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3415925012540015189875684426780911664515961 : Int) - (Nat.log2 98064005410494004120506671053674025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G019082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G019082F03LogDown_exact : rdn (q11EdgeS001G019082F03LogArgument / pow2z q11EdgeS001G019082F03LogK) = q11EdgeS001G019082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G019082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F03LogArgument = N3.frac (3415925012540015189875684426780911664515961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3138048173135808131856213473717568800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3415925012540015189875684426780911664515961 : Int) * 1 * (3138048173135808131856213473717568800000000 : Int) = (3415925012540015189875684426780911664515961 : Int) * 98064005410494004120506671053674025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F03LogArgument / pow2z q11EdgeS001G019082F03LogK) = N3.frac (3415925012540015189875684426780911664515961) (3138048173135808131856213473717568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3138048173135808131856213473717568800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196874319219 : Int) * 3138048173135808131856213473717568800000000 ≤ (3415925012540015189875684426780911664515961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278311509169811021123365397415131042932736 rfl
  have hInt18 : (3415925012540015189875684426780911664515961 : Int) * 1099511627776 < ((1196874319219 : Int)+1) * 3138048173135808131856213473717568800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2859736663965997110732848076302437757067263 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082F03LogArgument / pow2z q11EdgeS001G019082F03LogK)) = N3.frac (1196874319219) 1099511627776 := root129_rdn_cert (1196874319219 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082F03LogDown = N3.frac (1196874319219) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196874319219 : Int) * 1099511627776 = (1196874319219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082F03LogArgument / pow2z q11EdgeS001G019082F03LogK)) = q11EdgeS001G019082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082F03LogUp_exact : rup (q11EdgeS001G019082F03LogArgument / pow2z q11EdgeS001G019082F03LogK) = q11EdgeS001G019082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G019082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F03LogArgument = N3.frac (3415925012540015189875684426780911664515961) (98064005410494004120506671053674025000000) := rfl
  have hInt10 : (98064005410494004120506671053674025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3138048173135808131856213473717568800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3415925012540015189875684426780911664515961 : Int) * 1 * (3138048173135808131856213473717568800000000 : Int) = (3415925012540015189875684426780911664515961 : Int) * 98064005410494004120506671053674025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F03LogArgument / pow2z q11EdgeS001G019082F03LogK) = N3.frac (3415925012540015189875684426780911664515961) (3138048173135808131856213473717568800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3138048173135808131856213473717568800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196874319220 : Int)-1) * 3138048173135808131856213473717568800000000 < (3415925012540015189875684426780911664515961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278311509169811021123365397415131042932735 rfl
  have hInt18 : (3415925012540015189875684426780911664515961 : Int) * 1099511627776 ≤ (1196874319220 : Int) * 3138048173135808131856213473717568800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2859736663965997110732848076302437757067264 rfl
  have hBridge19 : (rup (q11EdgeS001G019082F03LogArgument / pow2z q11EdgeS001G019082F03LogK)) = N3.frac (1196874319220) 1099511627776 := root129_rup_cert (1196874319220 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082F03LogUp = N3.frac (299218579805) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196874319220 : Int) * 274877906944 = (299218579805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082F03LogArgument / pow2z q11EdgeS001G019082F03LogK)) = q11EdgeS001G019082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082F03LogY_exact : logCoordinate q11EdgeS001G019082F03LogDown = q11EdgeS001G019082F03LogY := by
  have hBridge1 : q11EdgeS001G019082F03LogDown = N3.frac (1196874319219) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196874319219 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97362691443 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082F03LogDown - (1 : Rat)) = N3.frac (97362691443) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196874319219 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296385946995 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082F03LogDown + (1 : Rat)) = N3.frac (2296385946995) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97362691443 : Int) * 1099511627776 * (2296385946995 : Int) = (97362691443 : Int) * 1099511627776 * (2296385946995 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082F03LogDown - (1 : Rat)) / (q11EdgeS001G019082F03LogDown + (1 : Rat))) = N3.frac (97362691443) (2296385946995) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082F03LogDown = ((q11EdgeS001G019082F03LogDown - (1 : Rat)) / (q11EdgeS001G019082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082F03LogDown = N3.frac (97362691443) (2296385946995) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt23 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97362691443 : Int) * 2296385946995 = (97362691443 : Int) * 2296385946995 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082F03LogDown = q11EdgeS001G019082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082F03LogH0 : Rat := ((44885071735383912381315573434340383415174401549993067164655844664433029959968197085475529500420045181063747324534904527170724 : Rat) / 44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875)
def q11EdgeS001G019082F03LogH1 : Rat := ((8515702748596890175361045244005819269856658304101471132562008076891449013870588989128012125602720203 : Rat) / 25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625)
def q11EdgeS001G019082F03LogH2 : Rat := ((323035329798627306948831742696925258310336170431895587697183399162652776224 : Rat) / 1613102514157778726958936546311926467573273343152691061310782940076556421875)
def q11EdgeS001G019082F03LogH3 : Rat := ((43760456080780139814441919522808144422648245330401 : Rat) / 305894879426565775832951207516783072067052141506875)
def q11EdgeS001G019082F03LogH4 : Rat := ((58092588036282575873630516 : Rat) / 522065453338056172003472475)
def q11EdgeS001G019082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082F03LogP1 : Rat := ((9479493685024825422249 : Rat) / 5273388417556122949530025)
def q11EdgeS001G019082F03LogP2 : Rat := ((89860800524425544091874324296719841144218001 : Rat) / 27808625402415070530268291592434824733368376500625)
def q11EdgeS001G019082F03LogP3 : Rat := ((851834891102567465788263741754640147691325344764885100179731704249 : Rat) / 146645683105252611541721504210175133415752122104790096482798449097868765625)
def q11EdgeS001G019082F03LogP4 : Rat := ((8074963470890598140084351857583785608505021568800660991102582829662613672914513812436001 : Rat) / 773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625)
def q11EdgeS001G019082F03LogP5 : Rat := ((76546565229113570772612468520195283121559239242861685455065103934590601443808660856471409526027951512113986249 : Rat) / 4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625)
def q11EdgeS001G019082F03LogP6 : Rat := ((725622681699722973090303832111858731013463963843542339509217256412346072367897365895016837037555950218250578499637065312250004654001 : Rat) / 21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625)
theorem q11EdgeS001G019082F03LogH6_exact : hsum (q11EdgeS001G019082F03LogY ^ 2) 6 0 = q11EdgeS001G019082F03LogH6 := by
  have hBridge1 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt2 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge6 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge8 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082F03LogH5_exact : hsum (q11EdgeS001G019082F03LogY ^ 2) 5 1 = q11EdgeS001G019082F03LogH5 := by
  have hBridge1 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt2 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge6 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge8 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9479493685024825422249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5273388417556122949530025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH6)) = q11EdgeS001G019082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 5 0 q11EdgeS001G019082F03LogH6 q11EdgeS001G019082F03LogH5 q11EdgeS001G019082F03LogH6_exact hBridge32
theorem q11EdgeS001G019082F03LogH4_exact : hsum (q11EdgeS001G019082F03LogY ^ 2) 4 2 = q11EdgeS001G019082F03LogH4 := by
  have hBridge1 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt2 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge6 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge8 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F03LogH4 = N3.frac (58092588036282575873630516) (522065453338056172003472475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58007272593117352444830275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9479493685024825422249 : Int) * (1 : Int) * (58007272593117352444830275 : Int) = (9479493685024825422249 : Int) * 5273388417556122949530025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH5) = N3.frac (9479493685024825422249) (58007272593117352444830275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58007272593117352444830275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522065453338056172003472475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58007272593117352444830275 + (9479493685024825422249 : Int) * 9) * (522065453338056172003472475 : Int) = (58092588036282575873630516 : Int) * 9 * 58007272593117352444830275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH5)) = N3.frac (58092588036282575873630516) (522065453338056172003472475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522065453338056172003472475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522065453338056172003472475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58092588036282575873630516 : Int) * 522065453338056172003472475 = (58092588036282575873630516 : Int) * 522065453338056172003472475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH5)) = q11EdgeS001G019082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 4 1 q11EdgeS001G019082F03LogH5 q11EdgeS001G019082F03LogH4 q11EdgeS001G019082F03LogH5_exact hBridge32
theorem q11EdgeS001G019082F03LogH3_exact : hsum (q11EdgeS001G019082F03LogY ^ 2) 3 3 = q11EdgeS001G019082F03LogH3 := by
  have hBridge1 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt2 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge6 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge8 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F03LogH3 = N3.frac (43760456080780139814441919522808144422648245330401) (305894879426565775832951207516783072067052141506875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F03LogH4 = N3.frac (58092588036282575873630516) (522065453338056172003472475) := rfl
  have hInt19 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522065453338056172003472475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305894879426565775832951207516783072067052141506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9479493685024825422249 : Int) * (58092588036282575873630516 : Int) * (305894879426565775832951207516783072067052141506875 : Int) = (61187591270743266877461306124848413069367972276 : Int) * 5273388417556122949530025 * 522065453338056172003472475 := rfl
  have hBridge23 : ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH4) = N3.frac (61187591270743266877461306124848413069367972276) (305894879426565775832951207516783072067052141506875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305894879426565775832951207516783072067052141506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (305894879426565775832951207516783072067052141506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305894879426565775832951207516783072067052141506875 + (61187591270743266877461306124848413069367972276 : Int) * 7) * (305894879426565775832951207516783072067052141506875 : Int) = (43760456080780139814441919522808144422648245330401 : Int) * 7 * 305894879426565775832951207516783072067052141506875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH4)) = N3.frac (43760456080780139814441919522808144422648245330401) (305894879426565775832951207516783072067052141506875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305894879426565775832951207516783072067052141506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305894879426565775832951207516783072067052141506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43760456080780139814441919522808144422648245330401 : Int) * 305894879426565775832951207516783072067052141506875 = (43760456080780139814441919522808144422648245330401 : Int) * 305894879426565775832951207516783072067052141506875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH4)) = q11EdgeS001G019082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 3 2 q11EdgeS001G019082F03LogH4 q11EdgeS001G019082F03LogH3 q11EdgeS001G019082F03LogH4_exact hBridge32
theorem q11EdgeS001G019082F03LogH2_exact : hsum (q11EdgeS001G019082F03LogY ^ 2) 2 4 = q11EdgeS001G019082F03LogH2 := by
  have hBridge1 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt2 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge6 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge8 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F03LogH2 = N3.frac (323035329798627306948831742696925258310336170431895587697183399162652776224) (1613102514157778726958936546311926467573273343152691061310782940076556421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F03LogH3 = N3.frac (43760456080780139814441919522808144422648245330401) (305894879426565775832951207516783072067052141506875) := rfl
  have hInt19 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (305894879426565775832951207516783072067052141506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1613102514157778726958936546311926467573273343152691061310782940076556421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9479493685024825422249 : Int) * (43760456080780139814441919522808144422648245330401 : Int) * (1613102514157778726958936546311926467573273343152691061310782940076556421875 : Int) = (414826967071561557044433434539964795681501801357375435026811147341491849 : Int) * 5273388417556122949530025 * 305894879426565775832951207516783072067052141506875 := rfl
  have hBridge23 : ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH3) = N3.frac (414826967071561557044433434539964795681501801357375435026811147341491849) (1613102514157778726958936546311926467573273343152691061310782940076556421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1613102514157778726958936546311926467573273343152691061310782940076556421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1613102514157778726958936546311926467573273343152691061310782940076556421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1613102514157778726958936546311926467573273343152691061310782940076556421875 + (414826967071561557044433434539964795681501801357375435026811147341491849 : Int) * 5) * (1613102514157778726958936546311926467573273343152691061310782940076556421875 : Int) = (323035329798627306948831742696925258310336170431895587697183399162652776224 : Int) * 5 * 1613102514157778726958936546311926467573273343152691061310782940076556421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH3)) = N3.frac (323035329798627306948831742696925258310336170431895587697183399162652776224) (1613102514157778726958936546311926467573273343152691061310782940076556421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1613102514157778726958936546311926467573273343152691061310782940076556421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1613102514157778726958936546311926467573273343152691061310782940076556421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323035329798627306948831742696925258310336170431895587697183399162652776224 : Int) * 1613102514157778726958936546311926467573273343152691061310782940076556421875 = (323035329798627306948831742696925258310336170431895587697183399162652776224 : Int) * 1613102514157778726958936546311926467573273343152691061310782940076556421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH3)) = q11EdgeS001G019082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 2 3 q11EdgeS001G019082F03LogH3 q11EdgeS001G019082F03LogH2 q11EdgeS001G019082F03LogH3_exact hBridge32
theorem q11EdgeS001G019082F03LogH1_exact : hsum (q11EdgeS001G019082F03LogY ^ 2) 1 5 = q11EdgeS001G019082F03LogH1 := by
  have hBridge1 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt2 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge6 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge8 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F03LogH1 = N3.frac (8515702748596890175361045244005819269856658304101471132562008076891449013870588989128012125602720203) (25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F03LogH2 = N3.frac (323035329798627306948831742696925258310336170431895587697183399162652776224) (1613102514157778726958936546311926467573273343152691061310782940076556421875) := rfl
  have hInt19 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1613102514157778726958936546311926467573273343152691061310782940076556421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8506516114490292177261984434951643366851899710533247776248407307407515222268102992787089926879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9479493685024825422249 : Int) * (323035329798627306948831742696925258310336170431895587697183399162652776224 : Int) * (8506516114490292177261984434951643366851899710533247776248407307407515222268102992787089926879296875 : Int) = (3062211368865999366353603018058634334919531189407785437866923161311263867495332113640732907807776 : Int) * 5273388417556122949530025 * 1613102514157778726958936546311926467573273343152691061310782940076556421875 := rfl
  have hBridge23 : ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH2) = N3.frac (3062211368865999366353603018058634334919531189407785437866923161311263867495332113640732907807776) (8506516114490292177261984434951643366851899710533247776248407307407515222268102992787089926879296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8506516114490292177261984434951643366851899710533247776248407307407515222268102992787089926879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8506516114490292177261984434951643366851899710533247776248407307407515222268102992787089926879296875 + (3062211368865999366353603018058634334919531189407785437866923161311263867495332113640732907807776 : Int) * 3) * (25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625 : Int) = (8515702748596890175361045244005819269856658304101471132562008076891449013870588989128012125602720203 : Int) * 3 * 8506516114490292177261984434951643366851899710533247776248407307407515222268102992787089926879296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH2)) = N3.frac (8515702748596890175361045244005819269856658304101471132562008076891449013870588989128012125602720203) (25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8515702748596890175361045244005819269856658304101471132562008076891449013870588989128012125602720203 : Int) * 25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625 = (8515702748596890175361045244005819269856658304101471132562008076891449013870588989128012125602720203 : Int) * 25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH2)) = q11EdgeS001G019082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 1 4 q11EdgeS001G019082F03LogH2 q11EdgeS001G019082F03LogH1 q11EdgeS001G019082F03LogH2_exact hBridge32
theorem q11EdgeS001G019082F03LogH0_exact : hsum (q11EdgeS001G019082F03LogY ^ 2) 0 6 = q11EdgeS001G019082F03LogH0 := by
  have hBridge1 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt2 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge6 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge8 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082F03LogH0 = N3.frac (44885071735383912381315573434340383415174401549993067164655844664433029959968197085475529500420045181063747324534904527170724) (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082F03LogH1 = N3.frac (8515702748596890175361045244005819269856658304101471132562008076891449013870588989128012125602720203) (25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625) := rfl
  have hInt19 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9479493685024825422249 : Int) * (8515702748596890175361045244005819269856658304101471132562008076891449013870588989128012125602720203 : Int) * (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 : Int) = (26908183476290922981484819558814688492021980316173359206811594901739807153723301470258772210250615318164165869220825998849 : Int) * 5273388417556122949530025 * 25519548343470876531785953304854930100555699131599743328745221922222545666804308978361269780637890625 := rfl
  have hBridge23 : ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH1) = N3.frac (26908183476290922981484819558814688492021980316173359206811594901739807153723301470258772210250615318164165869220825998849) (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 + (26908183476290922981484819558814688492021980316173359206811594901739807153723301470258772210250615318164165869220825998849 : Int) * 1) * (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 : Int) = (44885071735383912381315573434340383415174401549993067164655844664433029959968197085475529500420045181063747324534904527170724 : Int) * 1 * 44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH1)) = N3.frac (44885071735383912381315573434340383415174401549993067164655844664433029959968197085475529500420045181063747324534904527170724) (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44885071735383912381315573434340383415174401549993067164655844664433029959968197085475529500420045181063747324534904527170724 : Int) * 44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 = (44885071735383912381315573434340383415174401549993067164655844664433029959968197085475529500420045181063747324534904527170724 : Int) * 44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082F03LogY ^ 2) * q11EdgeS001G019082F03LogH1)) = q11EdgeS001G019082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 0 5 q11EdgeS001G019082F03LogH1 q11EdgeS001G019082F03LogH0 q11EdgeS001G019082F03LogH1_exact hBridge32
theorem q11EdgeS001G019082F03LogP0_exact : (q11EdgeS001G019082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082F03LogP0 := by
  have hBridge1 : q11EdgeS001G019082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082F03LogP1_exact : (q11EdgeS001G019082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082F03LogP1 := by
  have hBridge1 : q11EdgeS001G019082F03LogP1 = N3.frac (9479493685024825422249) (5273388417556122949530025) := rfl
  have hBridge2 : q11EdgeS001G019082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt4 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge8 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge10 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9479493685024825422249 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 1 * 5273388417556122949530025 := rfl
  have hBridge15 : (q11EdgeS001G019082F03LogP0 * (q11EdgeS001G019082F03LogY ^ 2)) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9479493685024825422249 : Int) * 5273388417556122949530025 = (9479493685024825422249 : Int) * 5273388417556122949530025 := rfl
  have hBridge19 : (q11EdgeS001G019082F03LogP0 * (q11EdgeS001G019082F03LogY ^ 2)) = q11EdgeS001G019082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 0 q11EdgeS001G019082F03LogP0 q11EdgeS001G019082F03LogP1 q11EdgeS001G019082F03LogP0_exact hBridge19
theorem q11EdgeS001G019082F03LogP2_exact : (q11EdgeS001G019082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082F03LogP2 := by
  have hBridge1 : q11EdgeS001G019082F03LogP2 = N3.frac (89860800524425544091874324296719841144218001) (27808625402415070530268291592434824733368376500625) := rfl
  have hBridge2 : q11EdgeS001G019082F03LogP1 = N3.frac (9479493685024825422249) (5273388417556122949530025) := rfl
  have hBridge3 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt4 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge8 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge10 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge9.trans hBridge8
  have hInt11 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27808625402415070530268291592434824733368376500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9479493685024825422249 : Int) * (9479493685024825422249 : Int) * (27808625402415070530268291592434824733368376500625 : Int) = (89860800524425544091874324296719841144218001 : Int) * 5273388417556122949530025 * 5273388417556122949530025 := rfl
  have hBridge15 : (q11EdgeS001G019082F03LogP1 * (q11EdgeS001G019082F03LogY ^ 2)) = N3.frac (89860800524425544091874324296719841144218001) (27808625402415070530268291592434824733368376500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27808625402415070530268291592434824733368376500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27808625402415070530268291592434824733368376500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89860800524425544091874324296719841144218001 : Int) * 27808625402415070530268291592434824733368376500625 = (89860800524425544091874324296719841144218001 : Int) * 27808625402415070530268291592434824733368376500625 := rfl
  have hBridge19 : (q11EdgeS001G019082F03LogP1 * (q11EdgeS001G019082F03LogY ^ 2)) = q11EdgeS001G019082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 1 q11EdgeS001G019082F03LogP1 q11EdgeS001G019082F03LogP2 q11EdgeS001G019082F03LogP1_exact hBridge19
theorem q11EdgeS001G019082F03LogP3_exact : (q11EdgeS001G019082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082F03LogP3 := by
  have hBridge1 : q11EdgeS001G019082F03LogP3 = N3.frac (851834891102567465788263741754640147691325344764885100179731704249) (146645683105252611541721504210175133415752122104790096482798449097868765625) := rfl
  have hBridge2 : q11EdgeS001G019082F03LogP2 = N3.frac (89860800524425544091874324296719841144218001) (27808625402415070530268291592434824733368376500625) := rfl
  have hBridge3 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt4 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge8 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge10 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge9.trans hBridge8
  have hInt11 : (27808625402415070530268291592434824733368376500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146645683105252611541721504210175133415752122104790096482798449097868765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89860800524425544091874324296719841144218001 : Int) * (9479493685024825422249 : Int) * (146645683105252611541721504210175133415752122104790096482798449097868765625 : Int) = (851834891102567465788263741754640147691325344764885100179731704249 : Int) * 27808625402415070530268291592434824733368376500625 * 5273388417556122949530025 := rfl
  have hBridge15 : (q11EdgeS001G019082F03LogP2 * (q11EdgeS001G019082F03LogY ^ 2)) = N3.frac (851834891102567465788263741754640147691325344764885100179731704249) (146645683105252611541721504210175133415752122104790096482798449097868765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146645683105252611541721504210175133415752122104790096482798449097868765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146645683105252611541721504210175133415752122104790096482798449097868765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (851834891102567465788263741754640147691325344764885100179731704249 : Int) * 146645683105252611541721504210175133415752122104790096482798449097868765625 = (851834891102567465788263741754640147691325344764885100179731704249 : Int) * 146645683105252611541721504210175133415752122104790096482798449097868765625 := rfl
  have hBridge19 : (q11EdgeS001G019082F03LogP2 * (q11EdgeS001G019082F03LogY ^ 2)) = q11EdgeS001G019082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 2 q11EdgeS001G019082F03LogP2 q11EdgeS001G019082F03LogP3 q11EdgeS001G019082F03LogP2_exact hBridge19
theorem q11EdgeS001G019082F03LogP4_exact : (q11EdgeS001G019082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082F03LogP4 := by
  have hBridge1 : q11EdgeS001G019082F03LogP4 = N3.frac (8074963470890598140084351857583785608505021568800660991102582829662613672914513812436001) (773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625) := rfl
  have hBridge2 : q11EdgeS001G019082F03LogP3 = N3.frac (851834891102567465788263741754640147691325344764885100179731704249) (146645683105252611541721504210175133415752122104790096482798449097868765625) := rfl
  have hBridge3 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt4 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge8 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge10 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge9.trans hBridge8
  have hInt11 : (146645683105252611541721504210175133415752122104790096482798449097868765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (851834891102567465788263741754640147691325344764885100179731704249 : Int) * (9479493685024825422249 : Int) * (773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625 : Int) = (8074963470890598140084351857583785608505021568800660991102582829662613672914513812436001 : Int) * 146645683105252611541721504210175133415752122104790096482798449097868765625 * 5273388417556122949530025 := rfl
  have hBridge15 : (q11EdgeS001G019082F03LogP3 * (q11EdgeS001G019082F03LogY ^ 2)) = N3.frac (8074963470890598140084351857583785608505021568800660991102582829662613672914513812436001) (773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8074963470890598140084351857583785608505021568800660991102582829662613672914513812436001 : Int) * 773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625 = (8074963470890598140084351857583785608505021568800660991102582829662613672914513812436001 : Int) * 773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625 := rfl
  have hBridge19 : (q11EdgeS001G019082F03LogP3 * (q11EdgeS001G019082F03LogY ^ 2)) = q11EdgeS001G019082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 3 q11EdgeS001G019082F03LogP3 q11EdgeS001G019082F03LogP4 q11EdgeS001G019082F03LogP3_exact hBridge19
theorem q11EdgeS001G019082F03LogP5_exact : (q11EdgeS001G019082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082F03LogP5 := by
  have hBridge1 : q11EdgeS001G019082F03LogP5 = N3.frac (76546565229113570772612468520195283121559239242861685455065103934590601443808660856471409526027951512113986249) (4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625) := rfl
  have hBridge2 : q11EdgeS001G019082F03LogP4 = N3.frac (8074963470890598140084351857583785608505021568800660991102582829662613672914513812436001) (773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625) := rfl
  have hBridge3 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt4 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge8 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge10 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge9.trans hBridge8
  have hInt11 : (773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8074963470890598140084351857583785608505021568800660991102582829662613672914513812436001 : Int) * (9479493685024825422249 : Int) * (4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625 : Int) = (76546565229113570772612468520195283121559239242861685455065103934590601443808660856471409526027951512113986249 : Int) * 773319646771844743387453130450149396986536337321204343295309755218865020206191181162462720625390625 * 5273388417556122949530025 := rfl
  have hBridge15 : (q11EdgeS001G019082F03LogP4 * (q11EdgeS001G019082F03LogY ^ 2)) = N3.frac (76546565229113570772612468520195283121559239242861685455065103934590601443808660856471409526027951512113986249) (4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76546565229113570772612468520195283121559239242861685455065103934590601443808660856471409526027951512113986249 : Int) * 4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625 = (76546565229113570772612468520195283121559239242861685455065103934590601443808660856471409526027951512113986249 : Int) * 4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625 := rfl
  have hBridge19 : (q11EdgeS001G019082F03LogP4 * (q11EdgeS001G019082F03LogY ^ 2)) = q11EdgeS001G019082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 4 q11EdgeS001G019082F03LogP4 q11EdgeS001G019082F03LogP5 q11EdgeS001G019082F03LogP4_exact hBridge19
theorem q11EdgeS001G019082F03LogP6_exact : (q11EdgeS001G019082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082F03LogP6 := by
  have hBridge1 : q11EdgeS001G019082F03LogP6 = N3.frac (725622681699722973090303832111858731013463963843542339509217256412346072367897365895016837037555950218250578499637065312250004654001) (21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625) := rfl
  have hBridge2 : q11EdgeS001G019082F03LogP5 = N3.frac (76546565229113570772612468520195283121559239242861685455065103934590601443808660856471409526027951512113986249) (4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625) := rfl
  have hBridge3 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hInt4 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge8 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge10 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge9.trans hBridge8
  have hInt11 : (4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76546565229113570772612468520195283121559239242861685455065103934590601443808660856471409526027951512113986249 : Int) * (9479493685024825422249 : Int) * (21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625 : Int) = (725622681699722973090303832111858731013463963843542339509217256412346072367897365895016837037555950218250578499637065312250004654001 : Int) * 4078014868355238314394008055889233520607489051788808527768093915411935468437679434909570066200890415067780287151425791015625 * 5273388417556122949530025 := rfl
  have hBridge15 : (q11EdgeS001G019082F03LogP5 * (q11EdgeS001G019082F03LogY ^ 2)) = N3.frac (725622681699722973090303832111858731013463963843542339509217256412346072367897365895016837037555950218250578499637065312250004654001) (21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (725622681699722973090303832111858731013463963843542339509217256412346072367897365895016837037555950218250578499637065312250004654001 : Int) * 21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625 = (725622681699722973090303832111858731013463963843542339509217256412346072367897365895016837037555950218250578499637065312250004654001 : Int) * 21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625 := rfl
  have hBridge19 : (q11EdgeS001G019082F03LogP5 * (q11EdgeS001G019082F03LogY ^ 2)) = q11EdgeS001G019082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03LogY ^ 2) 5 q11EdgeS001G019082F03LogP5 q11EdgeS001G019082F03LogP6 q11EdgeS001G019082F03LogP5_exact hBridge19
def q11EdgeS001G019082F03LogPositive : QI := ⟨((1951953768393 : Rat) / 549755813888), ((975976884197 : Rat) / 274877906944)⟩
theorem q11EdgeS001G019082F03LogPositive_exact : logPos q11EdgeS001G019082F03LogArgument q11EdgeS001G019082F03LogK = q11EdgeS001G019082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082F03LogArgument q11EdgeS001G019082F03LogK q11EdgeS001G019082F03LogDown q11EdgeS001G019082F03LogUp q11EdgeS001G019082F03LogY q11EdgeS001G019082F03LogH0 q11EdgeS001G019082F03LogP6 q11EdgeS001G019082F03LogPositive
    q11EdgeS001G019082F03LogDown_exact q11EdgeS001G019082F03LogUp_exact q11EdgeS001G019082F03LogY_exact q11EdgeS001G019082F03LogH0_exact q11EdgeS001G019082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F03LogDown = N3.frac (1196874319219) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082F03LogUp = N3.frac (299218579805) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G019082F03LogY = N3.frac (97362691443) (2296385946995) := rfl
  have hBridge7 : q11EdgeS001G019082F03LogH0 = N3.frac (44885071735383912381315573434340383415174401549993067164655844664433029959968197085475529500420045181063747324534904527170724) (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875) := rfl
  have hBridge8 : q11EdgeS001G019082F03LogP6 = N3.frac (725622681699722973090303832111858731013463963843542339509217256412346072367897365895016837037555950218250578499637065312250004654001) (21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196874319219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196874319218 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296385946995 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296385946994 rfl
  have hInt15 : (0 : Int) * 2296385946995 ≤ (97362691443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97362691443 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G019082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97362691443 : Int) * (44885071735383912381315573434340383415174401549993067164655844664433029959968197085475529500420045181063747324534904527170724 : Int) * (103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625 : Int) = (4370131389769104406328175534698290570685939822144155937141561879349730972529958214926165875676440797856028697272008692962387010594914732 : Int) * 2296385946995 * 44858163551907621458334088614781568726682379569676893805449033069531290152814473784005270728209794565745583158665683701171875 := rfl
  have hBridge21 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogH0) = N3.frac (4370131389769104406328175534698290570685939822144155937141561879349730972529958214926165875676440797856028697272008692962387010594914732) (103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4370131389769104406328175534698290570685939822144155937141561879349730972529958214926165875676440797856028697272008692962387010594914732 : Int) * (103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625 : Int) = (8740262779538208812656351069396581141371879644288311874283123758699461945059916429852331751352881595712057394544017385924774021189829464 : Int) * 1 * 103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogH0)) = N3.frac (8740262779538208812656351069396581141371879644288311874283123758699461945059916429852331751352881595712057394544017385924774021189829464) (103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49383679606630491342797009902945424451461014732662135833569595105695612835522422085201578011838715211629679534826192206498842135973836991904225077370848388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97362691443 : Int) * (725622681699722973090303832111858731013463963843542339509217256412346072367897365895016837037555950218250578499637065312250004654001 : Int) * (49383679606630491342797009902945424451461014732662135833569595105695612835522422085201578011838715211629679534826192206498842135973836991904225077370848388671875 : Int) = (70648577262372330607569844181027376688869426590298521129742267790526263819688539614328995835777374183948199581716413477482635651202813338413443 : Int) * 2296385946995 * 21504956373406171225216978197729542778137225051809996100289079624034582299088853898432702036270943405930464114556717641797877508167326534961181640625 := rfl
  have hBridge31 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) = N3.frac (70648577262372330607569844181027376688869426590298521129742267790526263819688539614328995835777374183948199581716413477482635651202813338413443) (49383679606630491342797009902945424451461014732662135833569595105695612835522422085201578011838715211629679534826192206498842135973836991904225077370848388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296385946995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97362691443 : Int) * (97362691443 : Int) * (5273388417556122949530025 : Int) = (9479493685024825422249 : Int) * 2296385946995 * 2296385946995 := rfl
  have hBridge36 : (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) = N3.frac (9479493685024825422249) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G019082F03LogY ^ 2) = (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogY) := pow_two q11EdgeS001G019082F03LogY
  have hBridge38 : (q11EdgeS001G019082F03LogY ^ 2) = N3.frac (9479493685024825422249) (5273388417556122949530025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5273388417556122949530025 - (9479493685024825422249 : Int) * 1) * (5273388417556122949530025 : Int) = (5263908923871098124107776 : Int) * 1 * 5273388417556122949530025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2)) = N3.frac (5263908923871098124107776) (5273388417556122949530025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49383679606630491342797009902945424451461014732662135833569595105695612835522422085201578011838715211629679534826192206498842135973836991904225077370848388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5273388417556122949530025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49294907029701426015009348382242804250803949509445147148911777773891197380467611174649568913122054603165132979469309045682794910741417014994171382988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5263908923871098124107776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (70648577262372330607569844181027376688869426590298521129742267790526263819688539614328995835777374183948199581716413477482635651202813338413443 : Int) * 5273388417556122949530025 * (49294907029701426015009348382242804250803949509445147148911777773891197380467611174649568913122054603165132979469309045682794910741417014994171382988800000000000 : Int) = (70648577262372330607569844181027376688869426590298521129742267790526263819688539614328995835777374183948199581716413477482635651202813338413443 : Int) * 49383679606630491342797009902945424451461014732662135833569595105695612835522422085201578011838715211629679534826192206498842135973836991904225077370848388671875 * (5263908923871098124107776 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) / ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2))) = N3.frac (70648577262372330607569844181027376688869426590298521129742267790526263819688539614328995835777374183948199581716413477482635651202813338413443) (49294907029701426015009348382242804250803949509445147148911777773891197380467611174649568913122054603165132979469309045682794910741417014994171382988800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49294907029701426015009348382242804250803949509445147148911777773891197380467611174649568913122054603165132979469309045682794910741417014994171382988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24647453514850713007504674191121402125401974754722573574455888886945598690233805587324784456561027301582566489734654522841397455370708507497085691494400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (70648577262372330607569844181027376688869426590298521129742267790526263819688539614328995835777374183948199581716413477482635651202813338413443 : Int) * (24647453514850713007504674191121402125401974754722573574455888886945598690233805587324784456561027301582566489734654522841397455370708507497085691494400000000000 : Int) = (70648577262372330607569844181027376688869426590298521129742267790526263819688539614328995835777374183948199581716413477482635651202813338413443 : Int) * 1 * 49294907029701426015009348382242804250803949509445147148911777773891197380467611174649568913122054603165132979469309045682794910741417014994171382988800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) / ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2)))) = N3.frac (70648577262372330607569844181027376688869426590298521129742267790526263819688539614328995835777374183948199581716413477482635651202813338413443) (24647453514850713007504674191121402125401974754722573574455888886945598690233805587324784456561027301582566489734654522841397455370708507497085691494400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G019082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G019082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G019082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G019082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((299218579805 : Int) * 1099511627776 - (1196874319219 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G019082F03LogUp - q11EdgeS001G019082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196874319219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196874319219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196874319219 : Int) = (1 : Int) * 1099511627776 * (1196874319219 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G019082F03LogUp - q11EdgeS001G019082F03LogDown) / q11EdgeS001G019082F03LogDown) = N3.frac (1) (1196874319219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24647453514850713007504674191121402125401974754722573574455888886945598690233805587324784456561027301582566489734654522841397455370708507497085691494400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (271121988663357843082551416102335423379421722301948309319014777756401585592571861460572629022171300317408231387081199751255372009077793582467942606438400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8740262779538208812656351069396581141371879644288311874283123758699461945059916429852331751352881595712057394544017385924774021189829464 : Int) * 24647453514850713007504674191121402125401974754722573574455888886945598690233805587324784456561027301582566489734654522841397455370708507497085691494400000000000 - (70648577262372330607569844181027376688869426590298521129742267790526263819688539614328995835777374183948199581716413477482635651202813338413443 : Int) * 103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625) * (271121988663357843082551416102335423379421722301948309319014777756401585592571861460572629022171300317408231387081199751255372009077793582467942606438400000000000 : Int) = (23003973621094792072787525899489353597726998137683566389052117942260850902597803199762433062693350288483081798789430197301622928597734280273874042208093575608159 : Int) * 103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625 * 24647453514850713007504674191121402125401974754722573574455888886945598690233805587324784456561027301582566489734654522841397455370708507497085691494400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) / ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2))))) = N3.frac (23003973621094792072787525899489353597726998137683566389052117942260850902597803199762433062693350288483081798789430197301622928597734280273874042208093575608159) (271121988663357843082551416102335423379421722301948309319014777756401585592571861460572629022171300317408231387081199751255372009077793582467942606438400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G019082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (271121988663357843082551416102335423379421722301948309319014777756401585592571861460572629022171300317408231387081199751255372009077793582467942606438400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23003973621094792072787525899489353597726998137683566389052117942260850902597803199762433062693350288483081798789430197301622928597734280273874042208093575608159 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 271121988663357843082551416102335423379421722301948309319014777756401585592571861460572629022171300317408231387081199751255372009077793582467942606438400000000000) * (529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000 : Int) = (1880158562051083032323894532727453580198548449730325043681139968087933696034601076717198690105379518100215818006924712046890631297685806564170241473192524883585733831547 : Int) * 271121988663357843082551416102335423379421722301948309319014777756401585592571861460572629022171300317408231387081199751255372009077793582467942606438400000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) / ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2))))) + ((q11EdgeS001G019082F03LogK : Rat) * L2.lo)) = N3.frac (1880158562051083032323894532727453580198548449730325043681139968087933696034601076717198690105379518100215818006924712046890631297685806564170241473192524883585733831547) (529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24647453514850713007504674191121402125401974754722573574455888886945598690233805587324784456561027301582566489734654522841397455370708507497085691494400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8740262779538208812656351069396581141371879644288311874283123758699461945059916429852331751352881595712057394544017385924774021189829464 : Int) * 24647453514850713007504674191121402125401974754722573574455888886945598690233805587324784456561027301582566489734654522841397455370708507497085691494400000000000 + (70648577262372330607569844181027376688869426590298521129742267790526263819688539614328995835777374183948199581716413477482635651202813338413443 : Int) * 103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625) * (54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000 : Int) = (4600794724218958725411245134336125392852714024057170708835900585765663151385538918268047419168244360744198037178332448832402745271766156978371673733997404140781 : Int) * 103011656388603976141354509018745420455494192532692514367596127096582683418354983645025544705271402354894075770051019406724712763134765625 * 24647453514850713007504674191121402125401974754722573574455888886945598690233805587324784456561027301582566489734654522841397455370708507497085691494400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) / ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2))))) = N3.frac (4600794724218958725411245134336125392852714024057170708835900585765663151385538918268047419168244360744198037178332448832402745271766156978371673733997404140781) (54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196874319219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4600794724218958725411245134336125392852714024057170708835900585765663151385538918268047419168244360744198037178332448832402745271766156978371673733997404140781 : Int) * 1196874319219 + (1 : Int) * 54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000) * (54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000 : Int) = (4600794724264263731009539513305488018324985243954117087633554781993025505358385721072963247993741918513795644286769178788397896079148578870739813284717404140781 : Int) * 54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000 * 1196874319219 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) / ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2))))) + ((q11EdgeS001G019082F03LogUp - q11EdgeS001G019082F03LogDown) / q11EdgeS001G019082F03LogDown)) = N3.frac (4600794724264263731009539513305488018324985243954117087633554781993025505358385721072963247993741918513795644286769178788397896079148578870739813284717404140781) (54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G019082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4600794724264263731009539513305488018324985243954117087633554781993025505358385721072963247993741918513795644286769178788397896079148578870739813284717404140781 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000) * (529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000 : Int) = (1880158562051525467057519106185177946818295881688525622130383648906711075274423731589043203982797913825584489037696728059053536978805756979865752965889560846492151239813 : Int) * 54224397732671568616510283220467084675884344460389661863802955551280317118514372292114525804434260063481646277416239950251074401815558716493588521287680000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) / ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2))))) + ((q11EdgeS001G019082F03LogUp - q11EdgeS001G019082F03LogDown) / q11EdgeS001G019082F03LogDown)) + ((q11EdgeS001G019082F03LogK : Rat) * L2.hi)) = N3.frac (1880158562051525467057519106185177946818295881688525622130383648906711075274423731589043203982797913825584489037696728059053536978805756979865752965889560846492151239813) (529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903907536786 : Int) * 529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000 ≤ (1880158562051083032323894532727453580198548449730325043681139968087933696034601076717198690105379518100215818006924712046890631297685806564170241473192524883585733831547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91810501216004683705446421509397327381727549826575628096247521751019535522088471414926726330021517093844559328288507545231037838177892550626270071535108775715350249472 rfl
  have hInt114 : (1880158562051083032323894532727453580198548449730325043681139968087933696034601076717198690105379518100215818006924712046890631297685806564170241473192524883585733831547 : Int) * 1099511627776 < ((3903907536786 : Int)+1) * 529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437724632892116103565161813065476546406205501544417163542453216054452311338403445500254189728906803838593392599604460718939610617052173040131430331664891224284649750527 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) / ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2))))) + ((q11EdgeS001G019082F03LogK : Rat) * L2.lo))) = N3.frac (3903907536786) 1099511627776 := root129_rdn_cert (3903907536786 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903907536788 : Int)-1) * 529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000 < (1880158562051525467057519106185177946818295881688525622130383648906711075274423731589043203982797913825584489037696728059053536978805756979865752965889560846492151239813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48737501260079619411041249751621191950715701088288129593251498090224428365214679435467422877720938919401718882768179215215061652727527472102117653981669294768167845887 rfl
  have hInt118 : (1880158562051525467057519106185177946818295881688525622130383648906711075274423731589043203982797913825584489037696728059053536978805756979865752965889560846492151239813 : Int) * 1099511627776 ≤ (3903907536788 : Int) * 529535134108120787270608234574873873787933051370992791638700737805471846860491916915180916058928320932437951927892968264170648455230065590757700403200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 480797632848041167859566984823252681837217350282704662045449239715247418495277237479713493181207382013036233045124789048955586802502538118655582749218330705231832154112 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) / ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2))))) + ((q11EdgeS001G019082F03LogUp - q11EdgeS001G019082F03LogDown) / q11EdgeS001G019082F03LogDown)) + ((q11EdgeS001G019082F03LogK : Rat) * L2.hi))) = N3.frac (3903907536788) 1099511627776 := root129_rup_cert (3903907536788 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G019082F03LogPositive.lo = N3.frac (1951953768393) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G019082F03LogPositive.hi = N3.frac (975976884197) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903907536786 : Int) * 549755813888 = (1951953768393 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) / ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2))))) + ((q11EdgeS001G019082F03LogK : Rat) * L2.lo))) = q11EdgeS001G019082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903907536788 : Int) * 274877906944 = (975976884197 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G019082F03LogY * q11EdgeS001G019082F03LogP6) / ((1 : Rat) - (q11EdgeS001G019082F03LogY ^ 2))))) + ((q11EdgeS001G019082F03LogUp - q11EdgeS001G019082F03LogDown) / q11EdgeS001G019082F03LogDown)) + ((q11EdgeS001G019082F03LogK : Rat) * L2.hi))) = q11EdgeS001G019082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G019082F03LogValue : QI := ⟨((1951953768393 : Rat) / 549755813888), ((975976884197 : Rat) / 274877906944)⟩
theorem q11EdgeS001G019082F03LogValue_exact : logI q11EdgeS001G019082F03LogArgument = q11EdgeS001G019082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082F03LogArgument q11EdgeS001G019082F03LogK q11EdgeS001G019082F03LogPositive q11EdgeS001G019082F03LogValue q11EdgeS001G019082F03LogK_exact q11EdgeS001G019082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F03LogArgument = N3.frac (3415925012540015189875684426780911664515961) (98064005410494004120506671053674025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98064005410494004120506671053674025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98064005410494004120506671053674024999999 rfl
  have hInt7 : (0 : Int) * 98064005410494004120506671053674025000000 < (3415925012540015189875684426780911664515961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3415925012540015189875684426780911664515960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082F03LogPositive.lo = N3.frac (1951953768393) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G019082F03LogPositive.hi = N3.frac (975976884197) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G019082F03LogValue.lo = N3.frac (1951953768393) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G019082F03LogValue.hi = N3.frac (975976884197) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1951953768393 : Int) * 549755813888 = (1951953768393 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G019082F03LogPositive.lo = q11EdgeS001G019082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (975976884197 : Int) * 274877906944 = (975976884197 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G019082F03LogPositive.hi = q11EdgeS001G019082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082F03AtanMagnitude : Rat := ((1847933161990353092469 : Rat) / 32680902012500000000)
def q11EdgeS001G019082F03AtanReduced : Rat := ((32680902012500000000 : Rat) / 1847933161990353092469)
def q11EdgeS001G019082F03AtanRatio : Rat := ((32680902012500000000 : Rat) / 1847933161990353092469)
def q11EdgeS001G019082F03AtanDown : Rat := ((19444984541 : Rat) / 1099511627776)
def q11EdgeS001G019082F03AtanUp : Rat := ((9722492271 : Rat) / 549755813888)
def q11EdgeS001G019082F03AtanIndex : Nat := 0
theorem q11EdgeS001G019082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082F03AtanArgument = q11EdgeS001G019082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082F03AtanArgument = N3.frac (1847933161990353092469) (32680902012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (0 : Int) * 32680902012500000000 ≤ (1847933161990353092469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847933161990353092469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082F03AtanMagnitude = N3.frac (1847933161990353092469) (32680902012500000000) := rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1847933161990353092469 : Int) * 32680902012500000000 = (1847933161990353092469 : Int) * 32680902012500000000 := rfl
  have hBridge11 : q11EdgeS001G019082F03AtanArgument = q11EdgeS001G019082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082F03AtanMagnitude = q11EdgeS001G019082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G019082F03AtanMagnitude = N3.frac (1847933161990353092469) (32680902012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt5 : (1 : Int) * 32680902012500000000 < (1847933161990353092469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1815252259977853092468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32680902012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1847933161990353092469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1847933161990353092469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32680902012500000000 * (1847933161990353092469 : Int) = (32680902012500000000 : Int) * 1 * (1847933161990353092469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082F03AtanMagnitude) = N3.frac (32680902012500000000) (1847933161990353092469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082F03AtanReduced = N3.frac (32680902012500000000) (1847933161990353092469) := rfl
  have hInt14 : (1847933161990353092469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1847933161990353092469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32680902012500000000 : Int) * 1847933161990353092469 = (32680902012500000000 : Int) * 1847933161990353092469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082F03AtanMagnitude) = q11EdgeS001G019082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082F03AtanIndex_exact : atIdx q11EdgeS001G019082F03AtanReduced = q11EdgeS001G019082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G019082F03AtanReduced = N3.frac (32680902012500000000) (1847933161990353092469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1847933161990353092469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847933161990353092468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32680902012500000000 : Int) * 8 < (1 : Int) * 1847933161990353092469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1586485945890353092468 rfl
  have hBridge13 : q11EdgeS001G019082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082F03AtanIndex]
theorem q11EdgeS001G019082F03AtanRatio_exact : (q11EdgeS001G019082F03AtanReduced - (q11EdgeS001G019082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082F03AtanReduced * ((q11EdgeS001G019082F03AtanIndex : Rat) / 4)) = q11EdgeS001G019082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G019082F03AtanReduced = N3.frac (32680902012500000000) (1847933161990353092469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1847933161990353092469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1847933161990353092469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32680902012500000000 : Int) * 1 - (0 : Int) * 1847933161990353092469) * (1847933161990353092469 : Int) = (32680902012500000000 : Int) * 1847933161990353092469 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082F03AtanReduced - ((q11EdgeS001G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (32680902012500000000) (1847933161990353092469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1847933161990353092469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32680902012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1847933161990353092469 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082F03AtanReduced * ((q11EdgeS001G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082F03AtanReduced * ((q11EdgeS001G019082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1847933161990353092469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1847933161990353092469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32680902012500000000 : Int) * 1 * (1847933161990353092469 : Int) = (32680902012500000000 : Int) * 1847933161990353092469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082F03AtanReduced - ((q11EdgeS001G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082F03AtanReduced * ((q11EdgeS001G019082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32680902012500000000) (1847933161990353092469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082F03AtanRatio = N3.frac (32680902012500000000) (1847933161990353092469) := rfl
  have hInt35 : (1847933161990353092469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1847933161990353092469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32680902012500000000 : Int) * 1847933161990353092469 = (32680902012500000000 : Int) * 1847933161990353092469 := rfl
  have hBridge38 : ((q11EdgeS001G019082F03AtanReduced - ((q11EdgeS001G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082F03AtanReduced * ((q11EdgeS001G019082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082F03AtanDown_exact : rdn q11EdgeS001G019082F03AtanRatio = q11EdgeS001G019082F03AtanDown := by
  have hBridge1 : q11EdgeS001G019082F03AtanRatio = N3.frac (32680902012500000000) (1847933161990353092469) := rfl
  have hInt2 : 0 < (1847933161990353092469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19444984541 : Int) * 1847933161990353092469 ≤ (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1248164625008751478271 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 < ((19444984541 : Int)+1) * 1847933161990353092469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599768536981601614197 rfl
  have hBridge5 : (rdn q11EdgeS001G019082F03AtanRatio) = N3.frac (19444984541) 1099511627776 := root129_rdn_cert (19444984541 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19444984541 : Int) * 1099511627776 = (19444984541 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082F03AtanRatio) = q11EdgeS001G019082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082F03AtanUp_exact : rup q11EdgeS001G019082F03AtanRatio = q11EdgeS001G019082F03AtanUp := by
  have hBridge1 : q11EdgeS001G019082F03AtanRatio = N3.frac (32680902012500000000) (1847933161990353092469) := rfl
  have hInt2 : 0 < (1847933161990353092469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19444984542 : Int)-1) * 1847933161990353092469 < (32680902012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1248164625008751478270 rfl
  have hInt4 : (32680902012500000000 : Int) * 1099511627776 ≤ (19444984542 : Int) * 1847933161990353092469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 599768536981601614198 rfl
  have hBridge5 : (rup q11EdgeS001G019082F03AtanRatio) = N3.frac (19444984542) 1099511627776 := root129_rup_cert (19444984542 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082F03AtanUp = N3.frac (9722492271) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19444984542 : Int) * 549755813888 = (9722492271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082F03AtanRatio) = q11EdgeS001G019082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082F03AtanH0 : Rat := ((8946563186980725719881672872844349035555064838783281217410571535072955223722944698063696922507093655585261976056432320240333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G019082F03AtanH1 : Rat := ((2466602165702338090210887625827741583466023264348065654001785061278401217210201133298995777016875547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G019082F03AtanH2 : Rat := ((1224151543129227297864063996731217391345558358835213953733753781910077074493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G019082F03AtanH3 : Rat := ((144653474107872597973248142527133039246615444140655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G019082F03AtanH4 : Rat := ((13294781048946723360941807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G019082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082F03AtanP1 : Rat := ((378107423799728980681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G019082F03AtanP2 : Rat := ((142965223932467857606985832667071271223761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G019082F03AtanP3 : Rat := ((54056212514056780478451786132086167183395267447260271997161241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G019082F03AtanP4 : Rat := ((20439055254060680275726257320339064696077835074516219879442538400388510390530985121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G019082F03AtanP5 : Rat := ((7728158527013198929094369931856291032246143126143580973097475074537291804026298054755975148164107447401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G019082F03AtanP6 : Rat := ((2922074111364868875415675921740589068599966136510802673894159442306458146033917453869901612172262977467349755043162552660081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G019082F03AtanH6_exact : hsum (-q11EdgeS001G019082F03AtanDown ^ 2) 6 0 = q11EdgeS001G019082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge8 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (-378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082F03AtanH5_exact : hsum (-q11EdgeS001G019082F03AtanDown ^ 2) 5 1 = q11EdgeS001G019082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge8 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (-378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-378107423799728980681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH6)) = q11EdgeS001G019082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F03AtanDown ^ 2) 5 0 q11EdgeS001G019082F03AtanH6 q11EdgeS001G019082F03AtanH5 q11EdgeS001G019082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d49911af61b4314f : q11EdgeS001G019082F03AtanH4 = N3.frac (13294781048946723360941807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanH4_exact : hsum (-q11EdgeS001G019082F03AtanDown ^ 2) 4 2 = q11EdgeS001G019082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge8 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (-378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F03AtanH4 = N3.frac (13294781048946723360941807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d49911af61b4314f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-378107423799728980681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-378107423799728980681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH5) = N3.frac (-378107423799728980681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-378107423799728980681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294781048946723360941807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH5)) = N3.frac (13294781048946723360941807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294781048946723360941807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294781048946723360941807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH5)) = q11EdgeS001G019082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F03AtanDown ^ 2) 4 1 q11EdgeS001G019082F03AtanH5 q11EdgeS001G019082F03AtanH4 q11EdgeS001G019082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d6fe924380de3dc3 : q11EdgeS001G019082F03AtanH3 = N3.frac (144653474107872597973248142527133039246615444140655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanH3_exact : hsum (-q11EdgeS001G019082F03AtanDown ^ 2) 3 3 = q11EdgeS001G019082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge8 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (-378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F03AtanH3 = N3.frac (144653474107872597973248142527133039246615444140655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6fe924380de3dc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F03AtanH4 = N3.frac (13294781048946723360941807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d49911af61b4314f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-378107423799728980681 : Int) * (13294781048946723360941807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5026855412398704130950844539854242760268230567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH4) = N3.frac (-5026855412398704130950844539854242760268230567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5026855412398704130950844539854242760268230567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144653474107872597973248142527133039246615444140655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH4)) = N3.frac (144653474107872597973248142527133039246615444140655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144653474107872597973248142527133039246615444140655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144653474107872597973248142527133039246615444140655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH4)) = q11EdgeS001G019082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F03AtanDown ^ 2) 3 2 q11EdgeS001G019082F03AtanH4 q11EdgeS001G019082F03AtanH3 q11EdgeS001G019082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fac7843579bd7f30 : q11EdgeS001G019082F03AtanH2 = N3.frac (1224151543129227297864063996731217391345558358835213953733753781910077074493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanH2_exact : hsum (-q11EdgeS001G019082F03AtanDown ^ 2) 2 4 = q11EdgeS001G019082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge8 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (-378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F03AtanH2 = N3.frac (1224151543129227297864063996731217391345558358835213953733753781910077074493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fac7843579bd7f30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F03AtanH3 = N3.frac (144653474107872597973248142527133039246615444140655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d6fe924380de3dc3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-378107423799728980681 : Int) * (144653474107872597973248142527133039246615444140655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-54694552438608507432234256725028024577596339917996848903863117141686055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH3) = N3.frac (-54694552438608507432234256725028024577596339917996848903863117141686055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-54694552438608507432234256725028024577596339917996848903863117141686055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224151543129227297864063996731217391345558358835213953733753781910077074493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH3)) = N3.frac (1224151543129227297864063996731217391345558358835213953733753781910077074493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224151543129227297864063996731217391345558358835213953733753781910077074493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224151543129227297864063996731217391345558358835213953733753781910077074493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH3)) = q11EdgeS001G019082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F03AtanDown ^ 2) 2 3 q11EdgeS001G019082F03AtanH3 q11EdgeS001G019082F03AtanH2 q11EdgeS001G019082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d87cd361e250b866 : q11EdgeS001G019082F03AtanH1 = N3.frac (2466602165702338090210887625827741583466023264348065654001785061278401217210201133298995777016875547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanH1_exact : hsum (-q11EdgeS001G019082F03AtanDown ^ 2) 1 5 = q11EdgeS001G019082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge8 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (-378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F03AtanH1 = N3.frac (2466602165702338090210887625827741583466023264348065654001785061278401217210201133298995777016875547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d87cd361e250b866
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F03AtanH2 = N3.frac (1224151543129227297864063996731217391345558358835213953733753781910077074493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fac7843579bd7f30
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-378107423799728980681 : Int) * (1224151543129227297864063996731217391345558358835213953733753781910077074493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-462860786313054955362444798091108900100458973868295287047995756262566066438701977525433394869733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH2) = N3.frac (-462860786313054955362444798091108900100458973868295287047995756262566066438701977525433394869733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-462860786313054955362444798091108900100458973868295287047995756262566066438701977525433394869733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466602165702338090210887625827741583466023264348065654001785061278401217210201133298995777016875547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH2)) = N3.frac (2466602165702338090210887625827741583466023264348065654001785061278401217210201133298995777016875547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466602165702338090210887625827741583466023264348065654001785061278401217210201133298995777016875547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466602165702338090210887625827741583466023264348065654001785061278401217210201133298995777016875547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH2)) = q11EdgeS001G019082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F03AtanDown ^ 2) 1 4 q11EdgeS001G019082F03AtanH2 q11EdgeS001G019082F03AtanH1 q11EdgeS001G019082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fd2943c8903e617b : q11EdgeS001G019082F03AtanH0 = N3.frac (8946563186980725719881672872844349035555064838783281217410571535072955223722944698063696922507093655585261976056432320240333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanH0_exact : hsum (-q11EdgeS001G019082F03AtanDown ^ 2) 0 6 = q11EdgeS001G019082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge8 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (-378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082F03AtanH0 = N3.frac (8946563186980725719881672872844349035555064838783281217410571535072955223722944698063696922507093655585261976056432320240333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd2943c8903e617b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082F03AtanH1 = N3.frac (2466602165702338090210887625827741583466023264348065654001785061278401217210201133298995777016875547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d87cd361e250b866
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-378107423799728980681 : Int) * (2466602165702338090210887625827741583466023264348065654001785061278401217210201133298995777016875547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-932640590412543276087058146087108997365733369978254547663135340388786565410041328024226608583930340142514829137744307507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH1) = N3.frac (-932640590412543276087058146087108997365733369978254547663135340388786565410041328024226608583930340142514829137744307507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-932640590412543276087058146087108997365733369978254547663135340388786565410041328024226608583930340142514829137744307507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946563186980725719881672872844349035555064838783281217410571535072955223722944698063696922507093655585261976056432320240333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH1)) = N3.frac (8946563186980725719881672872844349035555064838783281217410571535072955223722944698063696922507093655585261976056432320240333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946563186980725719881672872844349035555064838783281217410571535072955223722944698063696922507093655585261976056432320240333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946563186980725719881672872844349035555064838783281217410571535072955223722944698063696922507093655585261976056432320240333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082F03AtanDown ^ 2)) * q11EdgeS001G019082F03AtanH1)) = q11EdgeS001G019082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082F03AtanDown ^ 2) 0 5 q11EdgeS001G019082F03AtanH1 q11EdgeS001G019082F03AtanH0 q11EdgeS001G019082F03AtanH1_exact hBridge33
theorem q11EdgeS001G019082F03AtanP0_exact : (q11EdgeS001G019082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G019082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_219f793825bd59b7 : q11EdgeS001G019082F03AtanP1 = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanP1_exact : (q11EdgeS001G019082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G019082F03AtanP1 = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_219f793825bd59b7
  have hBridge2 : q11EdgeS001G019082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge10 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (378107423799728980681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F03AtanP0 * (q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (378107423799728980681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (378107423799728980681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F03AtanP0 * (q11EdgeS001G019082F03AtanDown ^ 2)) = q11EdgeS001G019082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03AtanDown ^ 2) 0 q11EdgeS001G019082F03AtanP0 q11EdgeS001G019082F03AtanP1 q11EdgeS001G019082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15edeee905b608a5 : q11EdgeS001G019082F03AtanP2 = N3.frac (142965223932467857606985832667071271223761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanP2_exact : (q11EdgeS001G019082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G019082F03AtanP2 = N3.frac (142965223932467857606985832667071271223761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15edeee905b608a5
  have hBridge2 : q11EdgeS001G019082F03AtanP1 = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_219f793825bd59b7
  have hBridge3 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge10 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (378107423799728980681 : Int) * (378107423799728980681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (142965223932467857606985832667071271223761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F03AtanP1 * (q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (142965223932467857606985832667071271223761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142965223932467857606985832667071271223761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (142965223932467857606985832667071271223761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F03AtanP1 * (q11EdgeS001G019082F03AtanDown ^ 2)) = q11EdgeS001G019082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03AtanDown ^ 2) 1 q11EdgeS001G019082F03AtanP1 q11EdgeS001G019082F03AtanP2 q11EdgeS001G019082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4fb74b34a50f5461 : q11EdgeS001G019082F03AtanP3 = N3.frac (54056212514056780478451786132086167183395267447260271997161241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanP3_exact : (q11EdgeS001G019082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G019082F03AtanP3 = N3.frac (54056212514056780478451786132086167183395267447260271997161241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fb74b34a50f5461
  have hBridge2 : q11EdgeS001G019082F03AtanP2 = N3.frac (142965223932467857606985832667071271223761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15edeee905b608a5
  have hBridge3 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge10 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142965223932467857606985832667071271223761 : Int) * (378107423799728980681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (54056212514056780478451786132086167183395267447260271997161241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F03AtanP2 * (q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (54056212514056780478451786132086167183395267447260271997161241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54056212514056780478451786132086167183395267447260271997161241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (54056212514056780478451786132086167183395267447260271997161241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F03AtanP2 * (q11EdgeS001G019082F03AtanDown ^ 2)) = q11EdgeS001G019082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03AtanDown ^ 2) 2 q11EdgeS001G019082F03AtanP2 q11EdgeS001G019082F03AtanP3 q11EdgeS001G019082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31be6b97ea6f089c : q11EdgeS001G019082F03AtanP4 = N3.frac (20439055254060680275726257320339064696077835074516219879442538400388510390530985121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanP4_exact : (q11EdgeS001G019082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G019082F03AtanP4 = N3.frac (20439055254060680275726257320339064696077835074516219879442538400388510390530985121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31be6b97ea6f089c
  have hBridge2 : q11EdgeS001G019082F03AtanP3 = N3.frac (54056212514056780478451786132086167183395267447260271997161241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fb74b34a50f5461
  have hBridge3 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge10 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54056212514056780478451786132086167183395267447260271997161241 : Int) * (378107423799728980681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20439055254060680275726257320339064696077835074516219879442538400388510390530985121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F03AtanP3 * (q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (20439055254060680275726257320339064696077835074516219879442538400388510390530985121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20439055254060680275726257320339064696077835074516219879442538400388510390530985121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20439055254060680275726257320339064696077835074516219879442538400388510390530985121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F03AtanP3 * (q11EdgeS001G019082F03AtanDown ^ 2)) = q11EdgeS001G019082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03AtanDown ^ 2) 3 q11EdgeS001G019082F03AtanP3 q11EdgeS001G019082F03AtanP4 q11EdgeS001G019082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_763c1b38ba780bca : q11EdgeS001G019082F03AtanP5 = N3.frac (7728158527013198929094369931856291032246143126143580973097475074537291804026298054755975148164107447401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanP5_exact : (q11EdgeS001G019082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G019082F03AtanP5 = N3.frac (7728158527013198929094369931856291032246143126143580973097475074537291804026298054755975148164107447401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_763c1b38ba780bca
  have hBridge2 : q11EdgeS001G019082F03AtanP4 = N3.frac (20439055254060680275726257320339064696077835074516219879442538400388510390530985121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31be6b97ea6f089c
  have hBridge3 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge10 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20439055254060680275726257320339064696077835074516219879442538400388510390530985121 : Int) * (378107423799728980681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7728158527013198929094369931856291032246143126143580973097475074537291804026298054755975148164107447401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F03AtanP4 * (q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (7728158527013198929094369931856291032246143126143580973097475074537291804026298054755975148164107447401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7728158527013198929094369931856291032246143126143580973097475074537291804026298054755975148164107447401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7728158527013198929094369931856291032246143126143580973097475074537291804026298054755975148164107447401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F03AtanP4 * (q11EdgeS001G019082F03AtanDown ^ 2)) = q11EdgeS001G019082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03AtanDown ^ 2) 4 q11EdgeS001G019082F03AtanP4 q11EdgeS001G019082F03AtanP5 q11EdgeS001G019082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_add22024a0707301 : q11EdgeS001G019082F03AtanP6 = N3.frac (2922074111364868875415675921740589068599966136510802673894159442306458146033917453869901612172262977467349755043162552660081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanP6_exact : (q11EdgeS001G019082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G019082F03AtanP6 = N3.frac (2922074111364868875415675921740589068599966136510802673894159442306458146033917453869901612172262977467349755043162552660081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_add22024a0707301
  have hBridge2 : q11EdgeS001G019082F03AtanP5 = N3.frac (7728158527013198929094369931856291032246143126143580973097475074537291804026298054755975148164107447401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_763c1b38ba780bca
  have hBridge3 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19444984541 : Int) * (19444984541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (378107423799728980681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082F03AtanDown ^ 2) = (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanDown) := pow_two q11EdgeS001G019082F03AtanDown
  have hBridge10 : (q11EdgeS001G019082F03AtanDown ^ 2) = N3.frac (378107423799728980681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7728158527013198929094369931856291032246143126143580973097475074537291804026298054755975148164107447401 : Int) * (378107423799728980681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2922074111364868875415675921740589068599966136510802673894159442306458146033917453869901612172262977467349755043162552660081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082F03AtanP5 * (q11EdgeS001G019082F03AtanDown ^ 2)) = N3.frac (2922074111364868875415675921740589068599966136510802673894159442306458146033917453869901612172262977467349755043162552660081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2922074111364868875415675921740589068599966136510802673894159442306458146033917453869901612172262977467349755043162552660081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2922074111364868875415675921740589068599966136510802673894159442306458146033917453869901612172262977467349755043162552660081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082F03AtanP5 * (q11EdgeS001G019082F03AtanDown ^ 2)) = q11EdgeS001G019082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082F03AtanDown ^ 2) 5 q11EdgeS001G019082F03AtanP5 q11EdgeS001G019082F03AtanP6 q11EdgeS001G019082F03AtanP5_exact hBridge19
def q11EdgeS001G019082F03AtanSeries : QI := ⟨((2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299 : Rat) / (45045 * 2 ^ 520)), ((2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G019082F03AtanShifted : QI := ⟨((2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299 : Rat) / (45045 * 2 ^ 520)), ((2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G019082F03AtanPositive : QI := ⟨((4580126683735127340292729856627131251260307589742003153006547579626469320404892893700299430021100846754649842508836226008491861726957489560278870353605908102879322661028811807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4580126683737809437998998923571014951379805740044901614671896365914597202555804517920144732283230134386379679615063651544795450750143594132732651911135481347523363584355937249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G019082F03AtanValue : QI := ⟨((1707665868481 : Rat) / 1099511627776), ((1707665868483 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3bc4bafbc19fc20c : q11EdgeS001G019082F03AtanSeries.lo = N3.frac (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c22c24b0f7f2768 : q11EdgeS001G019082F03AtanSeries.hi = N3.frac (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanSeries_exact : atser q11EdgeS001G019082F03AtanRatio = q11EdgeS001G019082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082F03AtanRatio q11EdgeS001G019082F03AtanDown q11EdgeS001G019082F03AtanUp q11EdgeS001G019082F03AtanH0 q11EdgeS001G019082F03AtanP6 q11EdgeS001G019082F03AtanSeries
    q11EdgeS001G019082F03AtanDown_exact q11EdgeS001G019082F03AtanUp_exact q11EdgeS001G019082F03AtanH0_exact q11EdgeS001G019082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F03AtanDown = N3.frac (19444984541) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082F03AtanUp = N3.frac (9722492271) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G019082F03AtanH0 = N3.frac (8946563186980725719881672872844349035555064838783281217410571535072955223722944698063696922507093655585261976056432320240333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fd2943c8903e617b
  have hBridge7 : q11EdgeS001G019082F03AtanP6 = N3.frac (2922074111364868875415675921740589068599966136510802673894159442306458146033917453869901612172262977467349755043162552660081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_add22024a0707301
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19444984541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19444984541 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19444984541 : Int) * (8946563186980725719881672872844349035555064838783281217410571535072955223722944698063696922507093655585261976056432320240333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (173965782865919904088060225361677425695576495144393560521804223549468253632477856120846499291459711095694597431852438610686036589692153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanH0) = N3.frac (173965782865919904088060225361677425695576495144393560521804223549468253632477856120846499291459711095694597431852438610686036589692153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19444984541 : Int) * (2922074111364868875415675921740589068599966136510802673894159442306458146033917453869901612172262977467349755043162552660081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (56819685923146187692949873247311680251159930037576053673373394625838260034093045352170317473880631025839247319054432624225373472807821 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanP6) = N3.frac (56819685923146187692949873247311680251159930037576053673373394625838260034093045352170317473880631025839247319054432624225373472807821) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (56819685923146187692949873247311680251159930037576053673373394625838260034093045352170317473880631025839247319054432624225373472807821 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (56819685923146187692949873247311680251159930037576053673373394625838260034093045352170317473880631025839247319054432624225373472807821 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanP6) / (13 : Rat)) = N3.frac (56819685923146187692949873247311680251159930037576053673373394625838260034093045352170317473880631025839247319054432624225373472807821) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((173965782865919904088060225361677425695576495144393560521804223549468253632477856120846499291459711095694597431852438610686036589692153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (56819685923146187692949873247311680251159930037576053673373394625838260034093045352170317473880631025839247319054432624225373472807821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanH0) - ((q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanP6) / (13 : Rat))) = N3.frac (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((173965782865919904088060225361677425695576495144393560521804223549468253632477856120846499291459711095694597431852438610686036589692153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (56819685923146187692949873247311680251159930037576053673373394625838260034093045352170317473880631025839247319054432624225373472807821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2734052446269076826244896542130757530439921685706857711951367041519976619773403785647820803104959531982255736207080932976623216860406134013570069255726160979829 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanH0) + ((q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanP6) / (13 : Rat))) = N3.frac (2734052446269076826244896542130757530439921685706857711951367041519976619773403785647820803104959531982255736207080932976623216860406134013570069255726160979829) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9722492271 : Int) * 1099511627776 - (19444984541 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G019082F03AtanUp - q11EdgeS001G019082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2734052446269076826244896542130757530439921685706857711951367041519976619773403785647820803104959531982255736207080932976623216860406134013570069255726160979829 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanH0) + ((q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G019082F03AtanUp - q11EdgeS001G019082F03AtanDown)) = N3.frac (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082F03AtanSeries.lo = N3.frac (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bc4bafbc19fc20c
  have hBridge52 : q11EdgeS001G019082F03AtanSeries.hi = N3.frac (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c22c24b0f7f2768
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanH0) - ((q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanP6) / (13 : Rat))) = q11EdgeS001G019082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanH0) + ((q11EdgeS001G019082F03AtanDown * q11EdgeS001G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G019082F03AtanUp - q11EdgeS001G019082F03AtanDown)) = q11EdgeS001G019082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_33b5d4b54f291843 : q11EdgeS001G019082F03AtanShifted.lo = N3.frac (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eab7556a1fcb79e7 : q11EdgeS001G019082F03AtanShifted.hi = N3.frac (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanShifted_exact : atanS q11EdgeS001G019082F03AtanReduced = q11EdgeS001G019082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082F03AtanReduced q11EdgeS001G019082F03AtanRatio q11EdgeS001G019082F03AtanIndex q11EdgeS001G019082F03AtanSeries q11EdgeS001G019082F03AtanShifted
    q11EdgeS001G019082F03AtanIndex_exact q11EdgeS001G019082F03AtanRatio_exact q11EdgeS001G019082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F03AtanSeries.lo = N3.frac (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bc4bafbc19fc20c
  have hBridge5 : q11EdgeS001G019082F03AtanSeries.hi = N3.frac (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c22c24b0f7f2768
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082F03AtanSeries.lo) = N3.frac (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082F03AtanSeries.hi) = N3.frac (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082F03AtanShifted.lo = N3.frac (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33b5d4b54f291843
  have hBridge17 : q11EdgeS001G019082F03AtanShifted.hi = N3.frac (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eab7556a1fcb79e7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082F03AtanSeries.lo) = q11EdgeS001G019082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082F03AtanSeries.hi) = q11EdgeS001G019082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b4d9b176a68f2620 : q11EdgeS001G019082F03AtanPositive.lo = N3.frac (4580126683735127340292729856627131251260307589742003153006547579626469320404892893700299430021100846754649842508836226008491861726957489560278870353605908102879322661028811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0124966b7359f75b : q11EdgeS001G019082F03AtanPositive.hi = N3.frac (4580126683737809437998998923571014951379805740044901614671896365914597202555804517920144732283230134386379679615063651544795450750143594132732651911135481347523363584355937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082F03AtanPositive_exact : atanP q11EdgeS001G019082F03AtanMagnitude = q11EdgeS001G019082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082F03AtanMagnitude q11EdgeS001G019082F03AtanReduced q11EdgeS001G019082F03AtanShifted q11EdgeS001G019082F03AtanPositive
    q11EdgeS001G019082F03AtanReduced_exact q11EdgeS001G019082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F03AtanMagnitude = N3.frac (1847933161990353092469) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (1 : Int) * 32680902012500000000 < (1847933161990353092469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1815252259977853092468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082F03AtanShifted.lo = N3.frac (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33b5d4b54f291843
  have hBridge24 : q11EdgeS001G019082F03AtanShifted.hi = N3.frac (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eab7556a1fcb79e7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2734052446409695989693880412193341577655954861949303315287710667010427345019728655622957145463278720394750732047975337088986978188731588078043610067348001957749 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4580126683735127340292729856627131251260307589742003153006547579626469320404892893700299430021100846754649842508836226008491861726957489560278870353605908102879322661028811807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082F03AtanShifted.hi) = N3.frac (4580126683735127340292729856627131251260307589742003153006547579626469320404892893700299430021100846754649842508836226008491861726957489560278870353605908102879322661028811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2734052446269076826244502781707310127359209543085253842007226503204816217721447308023063743962923267177965195906986940203614150876485086795484187417559602780299 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4580126683737809437998998923571014951379805740044901614671896365914597202555804517920144732283230134386379679615063651544795450750143594132732651911135481347523363584355937249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082F03AtanShifted.lo) = N3.frac (4580126683737809437998998923571014951379805740044901614671896365914597202555804517920144732283230134386379679615063651544795450750143594132732651911135481347523363584355937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082F03AtanPositive.lo = N3.frac (4580126683735127340292729856627131251260307589742003153006547579626469320404892893700299430021100846754649842508836226008491861726957489560278870353605908102879322661028811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4d9b176a68f2620
  have hBridge46 : q11EdgeS001G019082F03AtanPositive.hi = N3.frac (4580126683737809437998998923571014951379805740044901614671896365914597202555804517920144732283230134386379679615063651544795450750143594132732651911135481347523363584355937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0124966b7359f75b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4580126683735127340292729856627131251260307589742003153006547579626469320404892893700299430021100846754649842508836226008491861726957489560278870353605908102879322661028811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4580126683735127340292729856627131251260307589742003153006547579626469320404892893700299430021100846754649842508836226008491861726957489560278870353605908102879322661028811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082F03AtanShifted.hi) = q11EdgeS001G019082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4580126683737809437998998923571014951379805740044901614671896365914597202555804517920144732283230134386379679615063651544795450750143594132732651911135481347523363584355937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4580126683737809437998998923571014951379805740044901614671896365914597202555804517920144732283230134386379679615063651544795450750143594132732651911135481347523363584355937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082F03AtanShifted.lo) = q11EdgeS001G019082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082F03AtanValue_exact : atanI q11EdgeS001G019082F03AtanArgument = q11EdgeS001G019082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082F03AtanArgument q11EdgeS001G019082F03AtanMagnitude q11EdgeS001G019082F03AtanPositive q11EdgeS001G019082F03AtanValue
    q11EdgeS001G019082F03AtanMagnitude_exact q11EdgeS001G019082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F03AtanArgument = N3.frac (1847933161990353092469) (32680902012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32680902012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32680902012499999999 rfl
  have hInt7 : (0 : Int) * 32680902012500000000 ≤ (1847933161990353092469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847933161990353092469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082F03AtanPositive.lo = N3.frac (4580126683735127340292729856627131251260307589742003153006547579626469320404892893700299430021100846754649842508836226008491861726957489560278870353605908102879322661028811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4d9b176a68f2620
  have hBridge10 : q11EdgeS001G019082F03AtanPositive.hi = N3.frac (4580126683737809437998998923571014951379805740044901614671896365914597202555804517920144732283230134386379679615063651544795450750143594132732651911135481347523363584355937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0124966b7359f75b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707665868481 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4580126683735127340292729856627131251260307589742003153006547579626469320404892893700299430021100846754649842508836226008491861726957489560278870353605908102879322661028811807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 660864842731247001337013161146075039573297786277004686258349614478300975556181221388128451250307330466273351483091471458440640662919368667085716685469661120112748749737951232 rfl
  have hInt13 : (4580126683735127340292729856627131251260307589742003153006547579626469320404892893700299430021100846754649842508836226008491861726957489560278870353605908102879322661028811807 : Int) * 1099511627776 < ((1707665868481 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2288132755922387209357869436725909036658675033003192382587147579039505961624790085106209574926099724710960462247427396513763185759268781934657953819799177279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G019082F03AtanPositive.lo) = N3.frac (1707665868481) 1099511627776 := root129_rdn_cert (1707665868481 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707665868483 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4580126683737809437998998923571014951379805740044901614671896365914597202555804517920144732283230134386379679615063651544795450750143594132732651911135481347523363584355937249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 660864858951790505948411328897347919102320003510787403858289068360830066657344288034298508800477498624481615627561552480516458483945108911411713657388132025878453218101428223 rfl
  have hInt17 : (4580126683737809437998998923571014951379805740044901614671896365914597202555804517920144732283230134386379679615063651544795450750143594132732651911135481347523363584355937249 : Int) * 1099511627776 ≤ (1707665868483 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2288132739701843704746471268974636157129652815769409664987208125156976870523627018460039517375929556552752198102957315491687367938243041690331956847880706374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G019082F03AtanPositive.hi) = N3.frac (1707665868483) 1099511627776 := root129_rup_cert (1707665868483 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082F03AtanValue.lo = N3.frac (1707665868481) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G019082F03AtanValue.hi = N3.frac (1707665868483) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707665868481 : Int) * 1099511627776 = (1707665868481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082F03AtanPositive.lo) = q11EdgeS001G019082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707665868483 : Int) * 1099511627776 = (1707665868483 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082F03AtanPositive.hi) = q11EdgeS001G019082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082F03 : EV := ⟨⟨((1302135682087 : Rat) / 274877906944), ((5208542728355 : Rat) / 1099511627776)⟩, ⟨((1951953768393 : Rat) / 1099511627776), ((975976884197 : Rat) / 549755813888)⟩, ⟨((1707665868481 : Rat) / 1099511627776), ((1707665868483 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G019082F03AtU_exact : edge q11EdgeS001G019082F03U q11EdgeS001G019082Y = q11EdgeS001G019082F03 := by
  refine q11Edge082_exact q11EdgeS001G019082F03U q11EdgeS001G019082Y q11EdgeS001G019082F03LogArgument q11EdgeS001G019082F03AtanArgument q11EdgeS001G019082F03LogValue q11EdgeS001G019082F03AtanValue q11EdgeS001G019082F03
    q11EdgeS001G019082F03LogArgument_exact q11EdgeS001G019082F03AtanArgument_exact q11EdgeS001G019082F03LogValue_exact q11EdgeS001G019082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082F03U = N3.frac (1847933161990353092469) (313151729055571405000) := rfl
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
  have hInt18 : (0 : Int) * 313151729055571405000 ≤ (1847933161990353092469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847933161990353092469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082F03LogValue.lo = N3.frac (1951953768393) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G019082F03LogValue.hi = N3.frac (975976884197) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1951953768393 : Int) * (1099511627776 : Int) = (1951953768393 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.lo) = N3.frac (1951953768393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (975976884197 : Int) * (549755813888 : Int) = (975976884197 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.hi) = N3.frac (975976884197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082F03AtanValue.lo = N3.frac (1707665868481) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G019082F03AtanValue.hi = N3.frac (1707665868483) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1951953768393 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852442140617 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.lo) - (1 : Rat)) = N3.frac (852442140617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1847933161990353092469 : Int) * (852442140617 : Int) * (344313967354760230673349345280000 : Int) = (1575256100324198010447940101713373 : Int) * 313151729055571405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.lo) - (1 : Rat))) = N3.frac (1575256100324198010447940101713373) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (1707665868481 : Int) * (2151962295967251441708433408 : Int) = (348800380736989207612578125 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082F03AtanValue.lo) = N3.frac (348800380736989207612578125) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344313967354760230673349345280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1575256100324198010447940101713373 : Int) * 2151962295967251441708433408 + (348800380736989207612578125 : Int) * 344313967354760230673349345280000) * (344313967354760230673349345280000 : Int) = (1631064161242116283665952601713373 : Int) * 344313967354760230673349345280000 * 2151962295967251441708433408 := rfl
  have hBridge57 : ((q11EdgeS001G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F03AtanValue.lo)) = N3.frac (1631064161242116283665952601713373) (344313967354760230673349345280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((975976884197 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426221070309 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.hi) - (1 : Rat)) = N3.frac (426221070309) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1847933161990353092469 : Int) * (426221070309 : Int) * (172156983677380115336674672640000 : Int) = (787628050163022971804965227402921 : Int) * 313151729055571405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.hi) - (1 : Rat))) = N3.frac (787628050163022971804965227402921) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (1707665868483 : Int) * (2151962295967251441708433408 : Int) = (348800380737397718887734375 : Int) * 62630345811114281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082F03AtanValue.hi) = N3.frac (348800380737397718887734375) (2151962295967251441708433408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2151962295967251441708433408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((787628050163022971804965227402921 : Int) * 2151962295967251441708433408 + (348800380737397718887734375 : Int) * 172156983677380115336674672640000) * (172156983677380115336674672640000 : Int) = (815532080622014789315983977402921 : Int) * 172156983677380115336674672640000 * 2151962295967251441708433408 := rfl
  have hBridge77 : ((q11EdgeS001G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F03AtanValue.hi)) = N3.frac (815532080622014789315983977402921) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344313967354760230673349345280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5208542728348 : Int) * 344313967354760230673349345280000 ≤ (1631064161242116283665952601713373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128348803894469703502257820008448 rfl
  have hInt80 : (1631064161242116283665952601713373 : Int) * 1099511627776 < ((5208542728348 : Int)+1) * 344313967354760230673349345280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215965163460290527171091525271551 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F03AtanValue.lo))) = N3.frac (5208542728348) 1099511627776 := root129_rdn_cert (5208542728348 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172156983677380115336674672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5208542728355 : Int)-1) * 172156983677380115336674672640000 < (815532080622014789315983977402921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83077531132537899385073692573695 rfl
  have hInt84 : (815532080622014789315983977402921 : Int) * 1099511627776 ≤ (5208542728355 : Int) * 172156983677380115336674672640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89079452544842215951600980066304 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F03AtanValue.hi))) = N3.frac (5208542728355) 1099511627776 := root129_rup_cert (5208542728355 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082F03.g.lo = N3.frac (1302135682087) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5208542728348 : Int) * 274877906944 = (1302135682087 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F03AtanValue.lo))) = q11EdgeS001G019082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082F03.g.hi = N3.frac (5208542728355) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5208542728355 : Int) * 1099511627776 = (5208542728355 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082F03AtanValue.hi))) = q11EdgeS001G019082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082F03.l.lo = N3.frac (1951953768393) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1951953768393 : Int) * 1099511627776 = (1951953768393 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.lo) = q11EdgeS001G019082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082F03.l.hi = N3.frac (975976884197) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (975976884197 : Int) * 549755813888 = (975976884197 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082F03LogValue.hi) = q11EdgeS001G019082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082F03.a.lo = N3.frac (1707665868481) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707665868481 : Int) * 1099511627776 = (1707665868481 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G019082F03AtanValue.lo = q11EdgeS001G019082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082F03.a.hi = N3.frac (1707665868483) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1707665868483 : Int) * 1099511627776 = (1707665868483 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G019082F03AtanValue.hi = q11EdgeS001G019082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082F03_exact : edge (q11EdgeS001G019082X + frequencyEdge 3) q11EdgeS001G019082Y = q11EdgeS001G019082F03 := by
  rw [q11EdgeS001G019082F03U_exact]
  exact q11EdgeS001G019082F03AtU_exact

end Li2Lean.P0.Q11Data
end
