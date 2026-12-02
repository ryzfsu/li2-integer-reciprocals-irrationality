/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G029.Coordinates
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
def q11EdgeS001G029082P04U : Rat := ((20672965220766358739 : Rat) / 12535586291083805000)
def q11EdgeS001G029082P04LogArgument : Rat := ((429704216882422736021617420876841670121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082P04AtanArgument : Rat := ((20672965220766358739 : Rat) / 1527326377500000000)
theorem q11EdgeS001G029082P04U_exact : q11EdgeS001G029082X - pinnedEdge 4 = q11EdgeS001G029082P04U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 32 - (24 : Int) * 12535586291083805000) * (12535586291083805000 : Int) = (20672965220766358739 : Int) * 12535586291083805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G029082X - pinnedEdge 4) = N3.frac (20672965220766358739) (12535586291083805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082P04U = N3.frac (20672965220766358739) (12535586291083805000) := rfl
  have hInt9 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20672965220766358739 : Int) * 12535586291083805000 = (20672965220766358739 : Int) * 12535586291083805000 := rfl
  have hBridge12 : (q11EdgeS001G029082X - pinnedEdge 4) = q11EdgeS001G029082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082P04LogArgument_exact : q11EdgeS001G029082P04U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082P04LogArgument := by
  have hBridge1 : q11EdgeS001G029082P04U = N3.frac (20672965220766358739) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20672965220766358739 : Int) * (20672965220766358739 : Int) * (157140923661208226299241533278025000000 : Int) = (427371491019015463515367420876841670121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082P04U * q11EdgeS001G029082P04U) = N3.frac (427371491019015463515367420876841670121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04U ^ 2) = (q11EdgeS001G029082P04U * q11EdgeS001G029082P04U) := pow_two q11EdgeS001G029082P04U
  have hBridge8 : (q11EdgeS001G029082P04U ^ 2) = N3.frac (427371491019015463515367420876841670121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt10 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305465275500000 : Int) * (305465275500000 : Int) * (6285636946448329051969661331121 : Int) = (93309034536290900250000000000 : Int) * 2507117258216761 * 2507117258216761 := rfl
  have hBridge14 : (q11EdgeS001G029082Y * q11EdgeS001G029082Y) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G029082Y ^ 2) = (q11EdgeS001G029082Y * q11EdgeS001G029082Y) := pow_two q11EdgeS001G029082Y
  have hBridge16 : (q11EdgeS001G029082Y ^ 2) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := hBridge15.trans hBridge14
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((427371491019015463515367420876841670121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (429704216882422736021617420876841670121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082P04U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (429704216882422736021617420876841670121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082P04LogArgument = N3.frac (429704216882422736021617420876841670121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (429704216882422736021617420876841670121 : Int) * 157140923661208226299241533278025000000 = (429704216882422736021617420876841670121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082P04U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082P04AtanArgument_exact : q11EdgeS001G029082P04U / q11EdgeS001G029082Y = q11EdgeS001G029082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G029082P04U = N3.frac (20672965220766358739) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20672965220766358739 : Int) * 2507117258216761 * (1527326377500000000 : Int) = (20672965220766358739 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082P04U / q11EdgeS001G029082Y) = N3.frac (20672965220766358739) (1527326377500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082P04AtanArgument = N3.frac (20672965220766358739) (1527326377500000000) := rfl
  have hInt10 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20672965220766358739 : Int) * 1527326377500000000 = (20672965220766358739 : Int) * 1527326377500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082P04U / q11EdgeS001G029082Y) = q11EdgeS001G029082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082P04LogK : Int := 2
def q11EdgeS001G029082P04LogDown : Rat := ((751657766733 : Rat) / 1099511627776)
def q11EdgeS001G029082P04LogUp : Rat := ((375828883367 : Rat) / 549755813888)
def q11EdgeS001G029082P04LogY : Rat := ((-347853861043 : Rat) / 1851169394509)
theorem q11EdgeS001G029082P04LogK_exact : logRed q11EdgeS001G029082P04LogArgument = q11EdgeS001G029082P04LogK := by
  have hBridge1 : q11EdgeS001G029082P04LogArgument = N3.frac (429704216882422736021617420876841670121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (23385531759599534678553076535281576281 : Int) * 429704216882422736021617420876841670121 + (-63948087977405743091316887178106604540 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082P04LogArgument.num = (429704216882422736021617420876841670121 : Int) ∧ q11EdgeS001G029082P04LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (23385531759599534678553076535281576281) (-63948087977405743091316887178106604540) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 429704216882422736021617420876841670121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (429704216882422736021617420876841670121 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 429704216882422736021617420876841670121 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 157140923661208226299241533278025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (157140923661208226299241533278025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 157140923661208226299241533278025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (628563694644832905196966133112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (429704216882422736021617420876841670121 : Int) * 1 * (628563694644832905196966133112100000000 : Int) = (429704216882422736021617420876841670121 : Int) * 157140923661208226299241533278025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082P04LogArgument / pow2z (2 : Int)) = N3.frac (429704216882422736021617420876841670121) (628563694644832905196966133112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (628563694644832905196966133112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628563694644832905196966133112099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (429704216882422736021617420876841670121 : Int) * 3 ≤ (4 : Int) * 628563694644832905196966133112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1225142127932063412723012269817874989637 rfl
  have hBridge42 : (q11EdgeS001G029082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (628563694644832905196966133112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628563694644832905196966133112099999999 rfl
  have hInt45 : (2 : Int) * 628563694644832905196966133112100000000 ≤ (429704216882422736021617420876841670121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31985261357602397670919996406325010363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G029082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 429704216882422736021617420876841670121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G029082P04LogDown_exact : rdn (q11EdgeS001G029082P04LogArgument / pow2z q11EdgeS001G029082P04LogK) = q11EdgeS001G029082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P04LogArgument = N3.frac (429704216882422736021617420876841670121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (628563694644832905196966133112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (429704216882422736021617420876841670121 : Int) * 1 * (628563694644832905196966133112100000000 : Int) = (429704216882422736021617420876841670121 : Int) * 157140923661208226299241533278025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P04LogArgument / pow2z q11EdgeS001G029082P04LogK) = N3.frac (429704216882422736021617420876841670121) (628563694644832905196966133112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (628563694644832905196966133112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751657766733 : Int) * 628563694644832905196966133112100000000 ≤ (429704216882422736021617420876841670121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425509347376247650539180796797832880896 rfl
  have hInt18 : (429704216882422736021617420876841670121 : Int) * 1099511627776 < ((751657766733 : Int)+1) * 628563694644832905196966133112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203054347268585254657785336314267119103 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082P04LogArgument / pow2z q11EdgeS001G029082P04LogK)) = N3.frac (751657766733) 1099511627776 := root129_rdn_cert (751657766733 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P04LogDown = N3.frac (751657766733) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751657766733 : Int) * 1099511627776 = (751657766733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082P04LogArgument / pow2z q11EdgeS001G029082P04LogK)) = q11EdgeS001G029082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P04LogUp_exact : rup (q11EdgeS001G029082P04LogArgument / pow2z q11EdgeS001G029082P04LogK) = q11EdgeS001G029082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P04LogArgument = N3.frac (429704216882422736021617420876841670121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (628563694644832905196966133112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (429704216882422736021617420876841670121 : Int) * 1 * (628563694644832905196966133112100000000 : Int) = (429704216882422736021617420876841670121 : Int) * 157140923661208226299241533278025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P04LogArgument / pow2z q11EdgeS001G029082P04LogK) = N3.frac (429704216882422736021617420876841670121) (628563694644832905196966133112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (628563694644832905196966133112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751657766734 : Int)-1) * 628563694644832905196966133112100000000 < (429704216882422736021617420876841670121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425509347376247650539180796797832880895 rfl
  have hInt18 : (429704216882422736021617420876841670121 : Int) * 1099511627776 ≤ (751657766734 : Int) * 628563694644832905196966133112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203054347268585254657785336314267119104 rfl
  have hBridge19 : (rup (q11EdgeS001G029082P04LogArgument / pow2z q11EdgeS001G029082P04LogK)) = N3.frac (751657766734) 1099511627776 := root129_rup_cert (751657766734 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P04LogUp = N3.frac (375828883367) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751657766734 : Int) * 549755813888 = (375828883367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082P04LogArgument / pow2z q11EdgeS001G029082P04LogK)) = q11EdgeS001G029082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P04LogY_exact : logCoordinate q11EdgeS001G029082P04LogDown = q11EdgeS001G029082P04LogY := by
  have hBridge1 : q11EdgeS001G029082P04LogDown = N3.frac (751657766733) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751657766733 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-347853861043 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082P04LogDown - (1 : Rat)) = N3.frac (-347853861043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((751657766733 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1851169394509 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082P04LogDown + (1 : Rat)) = N3.frac (1851169394509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-347853861043 : Int) * 1099511627776 * (1851169394509 : Int) = (-347853861043 : Int) * 1099511627776 * (1851169394509 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082P04LogDown - (1 : Rat)) / (q11EdgeS001G029082P04LogDown + (1 : Rat))) = N3.frac (-347853861043) (1851169394509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082P04LogDown = ((q11EdgeS001G029082P04LogDown - (1 : Rat)) / (q11EdgeS001G029082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082P04LogDown = N3.frac (-347853861043) (1851169394509) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt23 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-347853861043 : Int) * 1851169394509 = (-347853861043 : Int) * 1851169394509 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082P04LogDown = q11EdgeS001G029082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082P04LogH0 : Rat := ((1657129668805915558780867263139759122692653086717101845432831321696451188041875692586600468450440542740081626367609501788467148 : Rat) / 1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465)
def q11EdgeS001G029082P04LogH1 : Rat := ((162738314014246072623758851566567268039076532375207666516105217175612831218410475355611211022864883267 : Rat) / 477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265)
def q11EdgeS001G029082P04LogH2 : Rat := ((28610784367921419685076279430449364084631177913749754285430933098388294280288 : Rat) / 139437699070135438353119332930729125798857180761334959371642044427489601288065)
def q11EdgeS001G029082P04LogH3 : Rat := ((1195422735331462404248695776149672563600135234533215 : Rat) / 8138003652107155938150360849150075274837962316912773)
def q11EdgeS001G029082P04LogH4 : Rat := ((38784130176617699250292532 : Rat) / 339255984589514950255757019)
def q11EdgeS001G029082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P04LogP1 : Rat := ((121002308642522753047849 : Rat) / 3426828127166817679351081)
def q11EdgeS001G029082P04LogP2 : Rat := ((14641558696820336535443015055171151418883526801 : Rat) / 11743151013141639160390131095454654076245255868561)
def q11EdgeS001G029082P04LogP3 : Rat := ((1771662404440267584918007543377941047455809449316640958769961026901049 : Rat) / 40241760193401280909991149474957900663450845818567087841743735765509264441)
def q11EdgeS001G029082P04LogP4 : Rat := ((214375241072435231484997330618382832746793815601624013216553269206863822564444927244085293601 : Rat) / 137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721)
def q11EdgeS001G029082P04LogP5 : Rat := ((25939899085562028269356342636671106447840198665090428635256598904506151082343442083916301490219142243030040766514249 : Rat) / 472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401)
def q11EdgeS001G029082P04LogP6 : Rat := ((3138787675307070271992058320711729616687975362898872016358871506276530590468723840661155081533366052533848803378065836076401901844437300401 : Rat) / 1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481)
theorem q11EdgeS001G029082P04LogH6_exact : hsum (q11EdgeS001G029082P04LogY ^ 2) 6 0 = q11EdgeS001G029082P04LogH6 := by
  have hBridge1 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt2 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge6 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge8 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082P04LogH5_exact : hsum (q11EdgeS001G029082P04LogY ^ 2) 5 1 = q11EdgeS001G029082P04LogH5 := by
  have hBridge1 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt2 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge6 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge8 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121002308642522753047849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3426828127166817679351081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH6)) = q11EdgeS001G029082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 5 0 q11EdgeS001G029082P04LogH6 q11EdgeS001G029082P04LogH5 q11EdgeS001G029082P04LogH6_exact hBridge32
theorem q11EdgeS001G029082P04LogH4_exact : hsum (q11EdgeS001G029082P04LogY ^ 2) 4 2 = q11EdgeS001G029082P04LogH4 := by
  have hBridge1 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt2 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge6 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge8 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P04LogH4 = N3.frac (38784130176617699250292532) (339255984589514950255757019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37695109398834994472861891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121002308642522753047849 : Int) * (1 : Int) * (37695109398834994472861891 : Int) = (121002308642522753047849 : Int) * 3426828127166817679351081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH5) = N3.frac (121002308642522753047849) (37695109398834994472861891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37695109398834994472861891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339255984589514950255757019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37695109398834994472861891 + (121002308642522753047849 : Int) * 9) * (339255984589514950255757019 : Int) = (38784130176617699250292532 : Int) * 9 * 37695109398834994472861891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH5)) = N3.frac (38784130176617699250292532) (339255984589514950255757019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339255984589514950255757019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339255984589514950255757019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38784130176617699250292532 : Int) * 339255984589514950255757019 = (38784130176617699250292532 : Int) * 339255984589514950255757019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH5)) = q11EdgeS001G029082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 4 1 q11EdgeS001G029082P04LogH5 q11EdgeS001G029082P04LogH4 q11EdgeS001G029082P04LogH5_exact hBridge32
theorem q11EdgeS001G029082P04LogH3_exact : hsum (q11EdgeS001G029082P04LogY ^ 2) 3 3 = q11EdgeS001G029082P04LogH3 := by
  have hBridge1 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt2 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge6 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge8 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P04LogH3 = N3.frac (1195422735331462404248695776149672563600135234533215) (8138003652107155938150360849150075274837962316912773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P04LogH4 = N3.frac (38784130176617699250292532) (339255984589514950255757019) := rfl
  have hInt19 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339255984589514950255757019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1162571950301022276878622978450010753548280330987539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121002308642522753047849 : Int) * (38784130176617699250292532 : Int) * (1162571950301022276878622978450010753548280330987539 : Int) = (4692969290062875338581828242808830007407843363668 : Int) * 3426828127166817679351081 * 339255984589514950255757019 := rfl
  have hBridge23 : ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH4) = N3.frac (4692969290062875338581828242808830007407843363668) (1162571950301022276878622978450010753548280330987539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1162571950301022276878622978450010753548280330987539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8138003652107155938150360849150075274837962316912773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1162571950301022276878622978450010753548280330987539 + (4692969290062875338581828242808830007407843363668 : Int) * 7) * (8138003652107155938150360849150075274837962316912773 : Int) = (1195422735331462404248695776149672563600135234533215 : Int) * 7 * 1162571950301022276878622978450010753548280330987539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH4)) = N3.frac (1195422735331462404248695776149672563600135234533215) (8138003652107155938150360849150075274837962316912773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8138003652107155938150360849150075274837962316912773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8138003652107155938150360849150075274837962316912773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1195422735331462404248695776149672563600135234533215 : Int) * 8138003652107155938150360849150075274837962316912773 = (1195422735331462404248695776149672563600135234533215 : Int) * 8138003652107155938150360849150075274837962316912773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH4)) = q11EdgeS001G029082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 3 2 q11EdgeS001G029082P04LogH4 q11EdgeS001G029082P04LogH3 q11EdgeS001G029082P04LogH4_exact hBridge32
theorem q11EdgeS001G029082P04LogH2_exact : hsum (q11EdgeS001G029082P04LogY ^ 2) 2 4 = q11EdgeS001G029082P04LogH2 := by
  have hBridge1 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt2 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge6 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge8 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P04LogH2 = N3.frac (28610784367921419685076279430449364084631177913749754285430933098388294280288) (139437699070135438353119332930729125798857180761334959371642044427489601288065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P04LogH3 = N3.frac (1195422735331462404248695776149672563600135234533215) (8138003652107155938150360849150075274837962316912773) := rfl
  have hInt19 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8138003652107155938150360849150075274837962316912773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27887539814027087670623866586145825159771436152266991874328408885497920257613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121002308642522753047849 : Int) * (1195422735331462404248695776149672563600135234533215 : Int) * (27887539814027087670623866586145825159771436152266991874328408885497920257613 : Int) = (144648910778866402890482568860707784971948352296552482220504842578074804535 : Int) * 3426828127166817679351081 * 8138003652107155938150360849150075274837962316912773 := rfl
  have hBridge23 : ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH3) = N3.frac (144648910778866402890482568860707784971948352296552482220504842578074804535) (27887539814027087670623866586145825159771436152266991874328408885497920257613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27887539814027087670623866586145825159771436152266991874328408885497920257613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139437699070135438353119332930729125798857180761334959371642044427489601288065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27887539814027087670623866586145825159771436152266991874328408885497920257613 + (144648910778866402890482568860707784971948352296552482220504842578074804535 : Int) * 5) * (139437699070135438353119332930729125798857180761334959371642044427489601288065 : Int) = (28610784367921419685076279430449364084631177913749754285430933098388294280288 : Int) * 5 * 27887539814027087670623866586145825159771436152266991874328408885497920257613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH3)) = N3.frac (28610784367921419685076279430449364084631177913749754285430933098388294280288) (139437699070135438353119332930729125798857180761334959371642044427489601288065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139437699070135438353119332930729125798857180761334959371642044427489601288065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139437699070135438353119332930729125798857180761334959371642044427489601288065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28610784367921419685076279430449364084631177913749754285430933098388294280288 : Int) * 139437699070135438353119332930729125798857180761334959371642044427489601288065 = (28610784367921419685076279430449364084631177913749754285430933098388294280288 : Int) * 139437699070135438353119332930729125798857180761334959371642044427489601288065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH3)) = q11EdgeS001G029082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 2 3 q11EdgeS001G029082P04LogH3 q11EdgeS001G029082P04LogH2 q11EdgeS001G029082P04LogH3_exact hBridge32
theorem q11EdgeS001G029082P04LogH1_exact : hsum (q11EdgeS001G029082P04LogY ^ 2) 1 5 = q11EdgeS001G029082P04LogH1 := by
  have hBridge1 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt2 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge6 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge8 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P04LogH1 = N3.frac (162738314014246072623758851566567268039076532375207666516105217175612831218410475355611211022864883267) (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P04LogH2 = N3.frac (28610784367921419685076279430449364084631177913749754285430933098388294280288) (139437699070135438353119332930729125798857180761334959371642044427489601288065) := rfl
  have hInt19 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139437699070135438353119332930729125798857180761334959371642044427489601288065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121002308642522753047849 : Int) * (28610784367921419685076279430449364084631177913749754285430933098388294280288 : Int) * (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 : Int) = (3461970960591892883466095852081574616533492189546466247830839588042217606636898326473580885881500512 : Int) * 3426828127166817679351081 * 139437699070135438353119332930729125798857180761334959371642044427489601288065 := rfl
  have hBridge23 : ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH2) = N3.frac (3461970960591892883466095852081574616533492189546466247830839588042217606636898326473580885881500512) (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 + (3461970960591892883466095852081574616533492189546466247830839588042217606636898326473580885881500512 : Int) * 3) * (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 : Int) = (162738314014246072623758851566567268039076532375207666516105217175612831218410475355611211022864883267 : Int) * 3 * 477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH2)) = N3.frac (162738314014246072623758851566567268039076532375207666516105217175612831218410475355611211022864883267) (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162738314014246072623758851566567268039076532375207666516105217175612831218410475355611211022864883267 : Int) * 477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 = (162738314014246072623758851566567268039076532375207666516105217175612831218410475355611211022864883267 : Int) * 477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH2)) = q11EdgeS001G029082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 1 4 q11EdgeS001G029082P04LogH2 q11EdgeS001G029082P04LogH1 q11EdgeS001G029082P04LogH2_exact hBridge32
theorem q11EdgeS001G029082P04LogH0_exact : hsum (q11EdgeS001G029082P04LogY ^ 2) 0 6 = q11EdgeS001G029082P04LogH0 := by
  have hBridge1 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt2 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge6 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge8 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P04LogH0 = N3.frac (1657129668805915558780867263139759122692653086717101845432831321696451188041875692586600468450440542740081626367609501788467148) (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P04LogH1 = N3.frac (162738314014246072623758851566567268039076532375207666516105217175612831218410475355611211022864883267) (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265) := rfl
  have hInt19 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121002308642522753047849 : Int) * (162738314014246072623758851566567268039076532375207666516105217175612831218410475355611211022864883267 : Int) * (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 : Int) = (19691711700315589214209170063907185915626295714801891995556882283345548504308878922619418554937383786823311815969535850442683 : Int) * 3426828127166817679351081 * 477829029160962539220878267143457080267629120556983600804823132762711840835320731087412890410950148265 := rfl
  have hBridge23 : ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH1) = N3.frac (19691711700315589214209170063907185915626295714801891995556882283345548504308878922619418554937383786823311815969535850442683) (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 + (19691711700315589214209170063907185915626295714801891995556882283345548504308878922619418554937383786823311815969535850442683 : Int) * 1) * (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 : Int) = (1657129668805915558780867263139759122692653086717101845432831321696451188041875692586600468450440542740081626367609501788467148 : Int) * 1 * 1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH1)) = N3.frac (1657129668805915558780867263139759122692653086717101845432831321696451188041875692586600468450440542740081626367609501788467148) (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1657129668805915558780867263139759122692653086717101845432831321696451188041875692586600468450440542740081626367609501788467148 : Int) * 1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 = (1657129668805915558780867263139759122692653086717101845432831321696451188041875692586600468450440542740081626367609501788467148 : Int) * 1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P04LogY ^ 2) * q11EdgeS001G029082P04LogH1)) = q11EdgeS001G029082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 0 5 q11EdgeS001G029082P04LogH1 q11EdgeS001G029082P04LogH0 q11EdgeS001G029082P04LogH1_exact hBridge32
theorem q11EdgeS001G029082P04LogP0_exact : (q11EdgeS001G029082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P04LogP0 := by
  have hBridge1 : q11EdgeS001G029082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082P04LogP1_exact : (q11EdgeS001G029082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P04LogP1 := by
  have hBridge1 : q11EdgeS001G029082P04LogP1 = N3.frac (121002308642522753047849) (3426828127166817679351081) := rfl
  have hBridge2 : q11EdgeS001G029082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt4 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge8 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge10 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121002308642522753047849 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1 * 3426828127166817679351081 := rfl
  have hBridge15 : (q11EdgeS001G029082P04LogP0 * (q11EdgeS001G029082P04LogY ^ 2)) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121002308642522753047849 : Int) * 3426828127166817679351081 = (121002308642522753047849 : Int) * 3426828127166817679351081 := rfl
  have hBridge19 : (q11EdgeS001G029082P04LogP0 * (q11EdgeS001G029082P04LogY ^ 2)) = q11EdgeS001G029082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 0 q11EdgeS001G029082P04LogP0 q11EdgeS001G029082P04LogP1 q11EdgeS001G029082P04LogP0_exact hBridge19
theorem q11EdgeS001G029082P04LogP2_exact : (q11EdgeS001G029082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P04LogP2 := by
  have hBridge1 : q11EdgeS001G029082P04LogP2 = N3.frac (14641558696820336535443015055171151418883526801) (11743151013141639160390131095454654076245255868561) := rfl
  have hBridge2 : q11EdgeS001G029082P04LogP1 = N3.frac (121002308642522753047849) (3426828127166817679351081) := rfl
  have hBridge3 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt4 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge8 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge10 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge9.trans hBridge8
  have hInt11 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11743151013141639160390131095454654076245255868561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121002308642522753047849 : Int) * (121002308642522753047849 : Int) * (11743151013141639160390131095454654076245255868561 : Int) = (14641558696820336535443015055171151418883526801 : Int) * 3426828127166817679351081 * 3426828127166817679351081 := rfl
  have hBridge15 : (q11EdgeS001G029082P04LogP1 * (q11EdgeS001G029082P04LogY ^ 2)) = N3.frac (14641558696820336535443015055171151418883526801) (11743151013141639160390131095454654076245255868561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11743151013141639160390131095454654076245255868561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11743151013141639160390131095454654076245255868561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14641558696820336535443015055171151418883526801 : Int) * 11743151013141639160390131095454654076245255868561 = (14641558696820336535443015055171151418883526801 : Int) * 11743151013141639160390131095454654076245255868561 := rfl
  have hBridge19 : (q11EdgeS001G029082P04LogP1 * (q11EdgeS001G029082P04LogY ^ 2)) = q11EdgeS001G029082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 1 q11EdgeS001G029082P04LogP1 q11EdgeS001G029082P04LogP2 q11EdgeS001G029082P04LogP1_exact hBridge19
theorem q11EdgeS001G029082P04LogP3_exact : (q11EdgeS001G029082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P04LogP3 := by
  have hBridge1 : q11EdgeS001G029082P04LogP3 = N3.frac (1771662404440267584918007543377941047455809449316640958769961026901049) (40241760193401280909991149474957900663450845818567087841743735765509264441) := rfl
  have hBridge2 : q11EdgeS001G029082P04LogP2 = N3.frac (14641558696820336535443015055171151418883526801) (11743151013141639160390131095454654076245255868561) := rfl
  have hBridge3 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt4 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge8 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge10 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge9.trans hBridge8
  have hInt11 : (11743151013141639160390131095454654076245255868561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40241760193401280909991149474957900663450845818567087841743735765509264441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14641558696820336535443015055171151418883526801 : Int) * (121002308642522753047849 : Int) * (40241760193401280909991149474957900663450845818567087841743735765509264441 : Int) = (1771662404440267584918007543377941047455809449316640958769961026901049 : Int) * 11743151013141639160390131095454654076245255868561 * 3426828127166817679351081 := rfl
  have hBridge15 : (q11EdgeS001G029082P04LogP2 * (q11EdgeS001G029082P04LogY ^ 2)) = N3.frac (1771662404440267584918007543377941047455809449316640958769961026901049) (40241760193401280909991149474957900663450845818567087841743735765509264441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40241760193401280909991149474957900663450845818567087841743735765509264441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40241760193401280909991149474957900663450845818567087841743735765509264441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1771662404440267584918007543377941047455809449316640958769961026901049 : Int) * 40241760193401280909991149474957900663450845818567087841743735765509264441 = (1771662404440267584918007543377941047455809449316640958769961026901049 : Int) * 40241760193401280909991149474957900663450845818567087841743735765509264441 := rfl
  have hBridge19 : (q11EdgeS001G029082P04LogP2 * (q11EdgeS001G029082P04LogY ^ 2)) = q11EdgeS001G029082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 2 q11EdgeS001G029082P04LogP2 q11EdgeS001G029082P04LogP3 q11EdgeS001G029082P04LogP2_exact hBridge19
theorem q11EdgeS001G029082P04LogP4_exact : (q11EdgeS001G029082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P04LogP4 := by
  have hBridge1 : q11EdgeS001G029082P04LogP4 = N3.frac (214375241072435231484997330618382832746793815601624013216553269206863822564444927244085293601) (137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721) := rfl
  have hBridge2 : q11EdgeS001G029082P04LogP3 = N3.frac (1771662404440267584918007543377941047455809449316640958769961026901049) (40241760193401280909991149474957900663450845818567087841743735765509264441) := rfl
  have hBridge3 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt4 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge8 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge10 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge9.trans hBridge8
  have hInt11 : (40241760193401280909991149474957900663450845818567087841743735765509264441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1771662404440267584918007543377941047455809449316640958769961026901049 : Int) * (121002308642522753047849 : Int) * (137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721 : Int) = (214375241072435231484997330618382832746793815601624013216553269206863822564444927244085293601 : Int) * 40241760193401280909991149474957900663450845818567087841743735765509264441 * 3426828127166817679351081 := rfl
  have hBridge15 : (q11EdgeS001G029082P04LogP3 * (q11EdgeS001G029082P04LogY ^ 2)) = N3.frac (214375241072435231484997330618382832746793815601624013216553269206863822564444927244085293601) (137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214375241072435231484997330618382832746793815601624013216553269206863822564444927244085293601 : Int) * 137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721 = (214375241072435231484997330618382832746793815601624013216553269206863822564444927244085293601 : Int) * 137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721 := rfl
  have hBridge19 : (q11EdgeS001G029082P04LogP3 * (q11EdgeS001G029082P04LogY ^ 2)) = q11EdgeS001G029082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 3 q11EdgeS001G029082P04LogP3 q11EdgeS001G029082P04LogP4 q11EdgeS001G029082P04LogP3_exact hBridge19
theorem q11EdgeS001G029082P04LogP5_exact : (q11EdgeS001G029082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P04LogP5 := by
  have hBridge1 : q11EdgeS001G029082P04LogP5 = N3.frac (25939899085562028269356342636671106447840198665090428635256598904506151082343442083916301490219142243030040766514249) (472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401) := rfl
  have hBridge2 : q11EdgeS001G029082P04LogP4 = N3.frac (214375241072435231484997330618382832746793815601624013216553269206863822564444927244085293601) (137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721) := rfl
  have hBridge3 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt4 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge8 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge10 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge9.trans hBridge8
  have hInt11 : (137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214375241072435231484997330618382832746793815601624013216553269206863822564444927244085293601 : Int) * (121002308642522753047849 : Int) * (472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401 : Int) = (25939899085562028269356342636671106447840198665090428635256598904506151082343442083916301490219142243030040766514249 : Int) * 137901595717449506268651736549338262703500467693213160405432361547680184945258508250335610508210721 * 3426828127166817679351081 := rfl
  have hBridge15 : (q11EdgeS001G029082P04LogP4 * (q11EdgeS001G029082P04LogY ^ 2)) = N3.frac (25939899085562028269356342636671106447840198665090428635256598904506151082343442083916301490219142243030040766514249) (472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25939899085562028269356342636671106447840198665090428635256598904506151082343442083916301490219142243030040766514249 : Int) * 472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401 = (25939899085562028269356342636671106447840198665090428635256598904506151082343442083916301490219142243030040766514249 : Int) * 472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401 := rfl
  have hBridge19 : (q11EdgeS001G029082P04LogP4 * (q11EdgeS001G029082P04LogY ^ 2)) = q11EdgeS001G029082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 4 q11EdgeS001G029082P04LogP4 q11EdgeS001G029082P04LogP5 q11EdgeS001G029082P04LogP4_exact hBridge19
theorem q11EdgeS001G029082P04LogP6_exact : (q11EdgeS001G029082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P04LogP6 := by
  have hBridge1 : q11EdgeS001G029082P04LogP6 = N3.frac (3138787675307070271992058320711729616687975362898872016358871506276530590468723840661155081533366052533848803378065836076401901844437300401) (1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481) := rfl
  have hBridge2 : q11EdgeS001G029082P04LogP5 = N3.frac (25939899085562028269356342636671106447840198665090428635256598904506151082343442083916301490219142243030040766514249) (472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401) := rfl
  have hBridge3 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hInt4 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge8 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge10 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge9.trans hBridge8
  have hInt11 : (472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25939899085562028269356342636671106447840198665090428635256598904506151082343442083916301490219142243030040766514249 : Int) * (121002308642522753047849 : Int) * (1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481 : Int) = (3138787675307070271992058320711729616687975362898872016358871506276530590468723840661155081533366052533848803378065836076401901844437300401 : Int) * 472565066985743136960074485736176605130455062338326104888102291316913604484146266569691500691342903016813366392969687139401 * 3426828127166817679351081 := rfl
  have hBridge15 : (q11EdgeS001G029082P04LogP5 * (q11EdgeS001G029082P04LogY ^ 2)) = N3.frac (3138787675307070271992058320711729616687975362898872016358871506276530590468723840661155081533366052533848803378065836076401901844437300401) (1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3138787675307070271992058320711729616687975362898872016358871506276530590468723840661155081533366052533848803378065836076401901844437300401 : Int) * 1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481 = (3138787675307070271992058320711729616687975362898872016358871506276530590468723840661155081533366052533848803378065836076401901844437300401 : Int) * 1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481 := rfl
  have hBridge19 : (q11EdgeS001G029082P04LogP5 * (q11EdgeS001G029082P04LogY ^ 2)) = q11EdgeS001G029082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04LogY ^ 2) 5 q11EdgeS001G029082P04LogP5 q11EdgeS001G029082P04LogP6 q11EdgeS001G029082P04LogP5_exact hBridge19
def q11EdgeS001G029082P04LogPositive : QI := ⟨((1106058227653 : Rat) / 1099511627776), ((276514557329 : Rat) / 274877906944)⟩
theorem q11EdgeS001G029082P04LogPositive_exact : logPos q11EdgeS001G029082P04LogArgument q11EdgeS001G029082P04LogK = q11EdgeS001G029082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082P04LogArgument q11EdgeS001G029082P04LogK q11EdgeS001G029082P04LogDown q11EdgeS001G029082P04LogUp q11EdgeS001G029082P04LogY q11EdgeS001G029082P04LogH0 q11EdgeS001G029082P04LogP6 q11EdgeS001G029082P04LogPositive
    q11EdgeS001G029082P04LogDown_exact q11EdgeS001G029082P04LogUp_exact q11EdgeS001G029082P04LogY_exact q11EdgeS001G029082P04LogH0_exact q11EdgeS001G029082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P04LogDown = N3.frac (751657766733) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082P04LogUp = N3.frac (375828883367) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G029082P04LogY = N3.frac (-347853861043) (1851169394509) := rfl
  have hBridge7 : q11EdgeS001G029082P04LogH0 = N3.frac (1657129668805915558780867263139759122692653086717101845432831321696451188041875692586600468450440542740081626367609501788467148) (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465) := rfl
  have hBridge8 : q11EdgeS001G029082P04LogP6 = N3.frac (3138787675307070271992058320711729616687975362898872016358871506276530590468723840661155081533366052533848803378065836076401901844437300401) (1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (751657766733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751657766732 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1851169394509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851169394508 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-347853861043 : Int) * 1 < (0 : Int) * 1851169394509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347853861042 rfl
  have hBridge16 : q11EdgeS001G029082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G029082P04LogY) = N3.frac (347853861043) (1851169394509) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-347853861043) (1851169394509))
  have hInt18 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-347853861043 : Int) * (1657129668805915558780867263139759122692653086717101845432831321696451188041875692586600468450440542740081626367609501788467148 : Int) * (3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685 : Int) = (-576438953543045562520551499439245485753621734823895774392870970767455362591350890434098704596118250086441856524955880471211911280362515364 : Int) * 1851169394509 * 1637437957105599969566658093075851936777026791002299953437274439413105639537566813663981049895503158953258314551639965938024465 := rfl
  have hBridge22 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogH0) = N3.frac (-576438953543045562520551499439245485753621734823895774392870970767455362591350890434098704596118250086441856524955880471211911280362515364) (3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-576438953543045562520551499439245485753621734823895774392870970767455362591350890434098704596118250086441856524955880471211911280362515364 : Int) * (3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685 : Int) = (-1152877907086091125041102998878490971507243469647791548785741941534910725182701780868197409192236500172883713049911760942423822560725030728 : Int) * 1 * 3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogH0)) = N3.frac (-1152877907086091125041102998878490971507243469647791548785741941534910725182701780868197409192236500172883713049911760942423822560725030728) (3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2997782354013521939459625966404037572095470054903005590842462053024129862241551703492467621556084004943728893650346944652659369096377862453641253939566351136829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347853861043 : Int) * (3138787675307070271992058320711729616687975362898872016358871506276530590468723840661155081533366052533848803378065836076401901844437300401 : Int) * (2997782354013521939459625966404037572095470054903005590842462053024129862241551703492467621556084004943728893650346944652659369096377862453641253939566351136829 : Int) = (1091839411849746624748961669892409922943566635774831724039940111764608374349046203106886712979580850206162879704245542336626323495615818096215502178243 : Int) * 1851169394509 * 1619399263463215897548946336216070719545123410059218910747786286841293056857514973344461257943503588764759778093589320439587175344488215000867042481 := rfl
  have hBridge32 : ((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) = N3.frac (1091839411849746624748961669892409922943566635774831724039940111764608374349046203106886712979580850206162879704245542336626323495615818096215502178243) (2997782354013521939459625966404037572095470054903005590842462053024129862241551703492467621556084004943728893650346944652659369096377862453641253939566351136829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1851169394509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-347853861043 : Int) * (-347853861043 : Int) * (3426828127166817679351081 : Int) = (121002308642522753047849 : Int) * 1851169394509 * 1851169394509 := rfl
  have hBridge37 : (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) = N3.frac (121002308642522753047849) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G029082P04LogY ^ 2) = (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogY) := pow_two q11EdgeS001G029082P04LogY
  have hBridge39 : (q11EdgeS001G029082P04LogY ^ 2) = N3.frac (121002308642522753047849) (3426828127166817679351081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3426828127166817679351081 - (121002308642522753047849 : Int) * 1) * (3426828127166817679351081 : Int) = (3305825818524294926303232 : Int) * 1 * 3426828127166817679351081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2)) = N3.frac (3305825818524294926303232) (3426828127166817679351081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2997782354013521939459625966404037572095470054903005590842462053024129862241551703492467621556084004943728893650346944652659369096377862453641253939566351136829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3426828127166817679351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2891929777758595423298781919406799191051223381485445448788978063808729276156245155034718898128165627022842352187241422178907837156893389312953819181666206220288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3305825818524294926303232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1091839411849746624748961669892409922943566635774831724039940111764608374349046203106886712979580850206162879704245542336626323495615818096215502178243 : Int) * 3426828127166817679351081 * (2891929777758595423298781919406799191051223381485445448788978063808729276156245155034718898128165627022842352187241422178907837156893389312953819181666206220288 : Int) = (1091839411849746624748961669892409922943566635774831724039940111764608374349046203106886712979580850206162879704245542336626323495615818096215502178243 : Int) * 2997782354013521939459625966404037572095470054903005590842462053024129862241551703492467621556084004943728893650346944652659369096377862453641253939566351136829 * (3305825818524294926303232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) / ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2))) = N3.frac (1091839411849746624748961669892409922943566635774831724039940111764608374349046203106886712979580850206162879704245542336626323495615818096215502178243) (2891929777758595423298781919406799191051223381485445448788978063808729276156245155034718898128165627022842352187241422178907837156893389312953819181666206220288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2891929777758595423298781919406799191051223381485445448788978063808729276156245155034718898128165627022842352187241422178907837156893389312953819181666206220288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1445964888879297711649390959703399595525611690742722724394489031904364638078122577517359449064082813511421176093620711089453918578446694656476909590833103110144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1091839411849746624748961669892409922943566635774831724039940111764608374349046203106886712979580850206162879704245542336626323495615818096215502178243 : Int) * (1445964888879297711649390959703399595525611690742722724394489031904364638078122577517359449064082813511421176093620711089453918578446694656476909590833103110144 : Int) = (1091839411849746624748961669892409922943566635774831724039940111764608374349046203106886712979580850206162879704245542336626323495615818096215502178243 : Int) * 1 * 2891929777758595423298781919406799191051223381485445448788978063808729276156245155034718898128165627022842352187241422178907837156893389312953819181666206220288 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) / ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2)))) = N3.frac (1091839411849746624748961669892409922943566635774831724039940111764608374349046203106886712979580850206162879704245542336626323495615818096215502178243) (1445964888879297711649390959703399595525611690742722724394489031904364638078122577517359449064082813511421176093620711089453918578446694656476909590833103110144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G029082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G029082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G029082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G029082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((375828883367 : Int) * 1099511627776 - (751657766733 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G029082P04LogUp - q11EdgeS001G029082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751657766733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (751657766733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (751657766733 : Int) = (1 : Int) * 1099511627776 * (751657766733 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G029082P04LogUp - q11EdgeS001G029082P04LogDown) / q11EdgeS001G029082P04LogDown) = N3.frac (1) (751657766733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1445964888879297711649390959703399595525611690742722724394489031904364638078122577517359449064082813511421176093620711089453918578446694656476909590833103110144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (185565494072843206328338506495269614759120166978649416297292759094393461886692397448061129296557294400632384265347991256479919550900659147581203397490248232468480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1152877907086091125041102998878490971507243469647791548785741941534910725182701780868197409192236500172883713049911760942423822560725030728 : Int) * 1445964888879297711649390959703399595525611690742722724394489031904364638078122577517359449064082813511421176093620711089453918578446694656476909590833103110144 - (1091839411849746624748961669892409922943566635774831724039940111764608374349046203106886712979580850206162879704245542336626323495615818096215502178243 : Int) * 3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685) * (185565494072843206328338506495269614759120166978649416297292759094393461886692397448061129296557294400632384265347991256479919550900659147581203397490248232468480 : Int) = (-70578028859590747246529911295449190715310904693082710226532456965381934929191755442950752845520216133408080119585775745486349770327865418672016221581327569276609 : Int) * 3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685 * 1445964888879297711649390959703399595525611690742722724394489031904364638078122577517359449064082813511421176093620711089453918578446694656476909590833103110144 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) / ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2))))) = N3.frac (-70578028859590747246529911295449190715310904693082710226532456965381934929191755442950752845520216133408080119585775745486349770327865418672016221581327569276609) (185565494072843206328338506495269614759120166978649416297292759094393461886692397448061129296557294400632384265347991256479919550900659147581203397490248232468480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G029082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (185565494072843206328338506495269614759120166978649416297292759094393461886692397448061129296557294400632384265347991256479919550900659147581203397490248232468480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17696904570850678093751764916922532535469071100106183652619625005187364758176078553014862947135667266906011988196181417129508929338518061407203998326325248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-70578028859590747246529911295449190715310904693082710226532456965381934929191755442950752845520216133408080119585775745486349770327865418672016221581327569276609 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 185565494072843206328338506495269614759120166978649416297292759094393461886692397448061129296557294400632384265347991256479919550900659147581203397490248232468480) * (17696904570850678093751764916922532535469071100106183652619625005187364758176078553014862947135667266906011988196181417129508929338518061407203998326325248000000000000000000000 : Int) = (17802273673250033840392628272882671159233947631639965023687904846069574528340573277125008182624834916346608176506024542480709318820721587777603933831735469577426059466571880207 : Int) * 185565494072843206328338506495269614759120166978649416297292759094393461886692397448061129296557294400632384265347991256479919550900659147581203397490248232468480 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) / ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2))))) + ((q11EdgeS001G029082P04LogK : Rat) * L2.lo)) = N3.frac (17802273673250033840392628272882671159233947631639965023687904846069574528340573277125008182624834916346608176506024542480709318820721587777603933831735469577426059466571880207) (17696904570850678093751764916922532535469071100106183652619625005187364758176078553014862947135667266906011988196181417129508929338518061407203998326325248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1445964888879297711649390959703399595525611690742722724394489031904364638078122577517359449064082813511421176093620711089453918578446694656476909590833103110144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1152877907086091125041102998878490971507243469647791548785741941534910725182701780868197409192236500172883713049911760942423822560725030728 : Int) * 1445964888879297711649390959703399595525611690742722724394489031904364638078122577517359449064082813511421176093620711089453918578446694656476909590833103110144 + (1091839411849746624748961669892409922943566635774831724039940111764608374349046203106886712979580850206162879704245542336626323495615818096215502178243 : Int) * 3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685) * (556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440 : Int) = (-211734085738055894615284832829647086328777073412701821132976943385391918728826818080086682144257879405946985700011909864189981711781327164391868730658046030582717 : Int) * 3031175031601227409835879289273849395212863633640998894030878217319621172062010769209484227917508700481399976381229219558458133093678662685 * 1445964888879297711649390959703399595525611690742722724394489031904364638078122577517359449064082813511421176093620711089453918578446694656476909590833103110144 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) / ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2))))) = N3.frac (-211734085738055894615284832829647086328777073412701821132976943385391918728826818080086682144257879405946985700011909864189981711781327164391868730658046030582717) (556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751657766733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-211734085738055894615284832829647086328777073412701821132976943385391918728826818080086682144257879405946985700011909864189981711781327164391868730658046030582717 : Int) * 751657766733 + (1 : Int) * 556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440) * (556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440 : Int) = (-211734085737315269683491536432067487237586465384799605836123848094817139475775280802184998936421176769463657128030366192447258757752772853745962801523676434863037 : Int) * 556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440 * 751657766733 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) / ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2))))) + ((q11EdgeS001G029082P04LogUp - q11EdgeS001G029082P04LogDown) / q11EdgeS001G029082P04LogDown)) = N3.frac (-211734085737315269683491536432067487237586465384799605836123848094817139475775280802184998936421176769463657128030366192447258757752772853745962801523676434863037) (556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G029082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53090713712552034281255294750767597606407213300318550957858875015562094274528235659044588841407001800718035964588544251388526788015554184221611994978975744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-211734085737315269683491536432067487237586465384799605836123848094817139475775280802184998936421176769463657128030366192447258757752772853745962801523676434863037 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440) * (53090713712552034281255294750767597606407213300318550957858875015562094274528235659044588841407001800718035964588544251388526788015554184221611994978975744000000000000000000000 : Int) = (53406821099997691782371311944456456942583385075307405612219362178742224428983792402293453004320163052820280119432996800432505845983087552888262754075249269512257619125513435859 : Int) * 556696482218529618985015519485808844277360500935948248891878277283180385660077192344183387889671883201897152796043973769439758652701977442743610192470744697405440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) / ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2))))) + ((q11EdgeS001G029082P04LogUp - q11EdgeS001G029082P04LogDown) / q11EdgeS001G029082P04LogDown)) + ((q11EdgeS001G029082P04LogK : Rat) * L2.hi)) = N3.frac (53406821099997691782371311944456456942583385075307405612219362178742224428983792402293453004320163052820280119432996800432505845983087552888262754075249269512257619125513435859) (53090713712552034281255294750767597606407213300318550957858875015562094274528235659044588841407001800718035964588544251388526788015554184221611994978975744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17696904570850678093751764916922532535469071100106183652619625005187364758176078553014862947135667266906011988196181417129508929338518061407203998326325248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1106058227653 : Int) * 17696904570850678093751764916922532535469071100106183652619625005187364758176078553014862947135667266906011988196181417129508929338518061407203998326325248000000000000000000000 ≤ (17802273673250033840392628272882671159233947631639965023687904846069574528340573277125008182624834916346608176506024542480709318820721587777603933831735469577426059466571880207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9599877208873613916064162871097513681109552648610392101939009785624782787400381239575349019949826571970990280851823065264845030675094049321980906805770564371822264907445829632 rfl
  have hInt115 : (17802273673250033840392628272882671159233947631639965023687904846069574528340573277125008182624834916346608176506024542480709318820721587777603933831735469577426059466571880207 : Int) * 1099511627776 < ((1106058227653 : Int)+1) * 17696904570850678093751764916922532535469071100106183652619625005187364758176078553014862947135667266906011988196181417129508929338518061407203998326325248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8097027361977064177687602045825018854359518451495791550680615219562581970775697313439513927185840694935021707344358351864663898663424012085223091520554683628177735092554170367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) / ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2))))) + ((q11EdgeS001G029082P04LogK : Rat) * L2.lo))) = N3.frac (1106058227653) 1099511627776 := root129_rdn_cert (1106058227653 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53090713712552034281255294750767597606407213300318550957858875015562094274528235659044588841407001800718035964588544251388526788015554184221611994978975744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1106058229316 : Int)-1) * 53090713712552034281255294750767597606407213300318550957858875015562094274528235659044588841407001800718035964588544251388526788015554184221611994978975744000000000000000000000 < (53406821099997691782371311944456456942583385075307405612219362178742224428983792402293453004320163052820280119432996800432505845983087552888262754075249269512257619125513435859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25192034551409929791567426874319252969616090382804261762849983497281857753435949848984273518952307124772704985028154280572322563902796256659519853402569029351507513087658819583 rfl
  have hInt119 : (53406821099997691782371311944456456942583385075307405612219362178742224428983792402293453004320163052820280119432996800432505845983087552888262754075249269512257619125513435859 : Int) * 1099511627776 ≤ (1106058229316 : Int) * 53090713712552034281255294750767597606407213300318550957858875015562094274528235659044588841407001800718035964588544251388526788015554184221611994978975744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27898679161142104489687867876448344636791122917514289195008891518280236521092285810060315322454694675945330979560389970816204224112757927562092141576406714648492486912341180416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) / ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2))))) + ((q11EdgeS001G029082P04LogUp - q11EdgeS001G029082P04LogDown) / q11EdgeS001G029082P04LogDown)) + ((q11EdgeS001G029082P04LogK : Rat) * L2.hi))) = N3.frac (1106058229316) 1099511627776 := root129_rup_cert (1106058229316 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G029082P04LogPositive.lo = N3.frac (1106058227653) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G029082P04LogPositive.hi = N3.frac (276514557329) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1106058227653 : Int) * 1099511627776 = (1106058227653 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) / ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2))))) + ((q11EdgeS001G029082P04LogK : Rat) * L2.lo))) = q11EdgeS001G029082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1106058229316 : Int) * 274877906944 = (276514557329 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G029082P04LogY * q11EdgeS001G029082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P04LogY) * q11EdgeS001G029082P04LogP6) / ((1 : Rat) - (q11EdgeS001G029082P04LogY ^ 2))))) + ((q11EdgeS001G029082P04LogUp - q11EdgeS001G029082P04LogDown) / q11EdgeS001G029082P04LogDown)) + ((q11EdgeS001G029082P04LogK : Rat) * L2.hi))) = q11EdgeS001G029082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G029082P04LogValue : QI := ⟨((1106058227653 : Rat) / 1099511627776), ((276514557329 : Rat) / 274877906944)⟩
theorem q11EdgeS001G029082P04LogValue_exact : logI q11EdgeS001G029082P04LogArgument = q11EdgeS001G029082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082P04LogArgument q11EdgeS001G029082P04LogK q11EdgeS001G029082P04LogPositive q11EdgeS001G029082P04LogValue q11EdgeS001G029082P04LogK_exact q11EdgeS001G029082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P04LogArgument = N3.frac (429704216882422736021617420876841670121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (429704216882422736021617420876841670121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429704216882422736021617420876841670120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P04LogPositive.lo = N3.frac (1106058227653) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G029082P04LogPositive.hi = N3.frac (276514557329) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G029082P04LogValue.lo = N3.frac (1106058227653) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G029082P04LogValue.hi = N3.frac (276514557329) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1106058227653 : Int) * 1099511627776 = (1106058227653 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G029082P04LogPositive.lo = q11EdgeS001G029082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (276514557329 : Int) * 274877906944 = (276514557329 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G029082P04LogPositive.hi = q11EdgeS001G029082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082P04AtanMagnitude : Rat := ((20672965220766358739 : Rat) / 1527326377500000000)
def q11EdgeS001G029082P04AtanReduced : Rat := ((1527326377500000000 : Rat) / 20672965220766358739)
def q11EdgeS001G029082P04AtanRatio : Rat := ((1527326377500000000 : Rat) / 20672965220766358739)
def q11EdgeS001G029082P04AtanDown : Rat := ((81232328963 : Rat) / 1099511627776)
def q11EdgeS001G029082P04AtanUp : Rat := ((20308082241 : Rat) / 274877906944)
def q11EdgeS001G029082P04AtanIndex : Nat := 0
theorem q11EdgeS001G029082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082P04AtanArgument = q11EdgeS001G029082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082P04AtanArgument = N3.frac (20672965220766358739) (1527326377500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (0 : Int) * 1527326377500000000 ≤ (20672965220766358739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20672965220766358739 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082P04AtanMagnitude = N3.frac (20672965220766358739) (1527326377500000000) := rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20672965220766358739 : Int) * 1527326377500000000 = (20672965220766358739 : Int) * 1527326377500000000 := rfl
  have hBridge11 : q11EdgeS001G029082P04AtanArgument = q11EdgeS001G029082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082P04AtanMagnitude = q11EdgeS001G029082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G029082P04AtanMagnitude = N3.frac (20672965220766358739) (1527326377500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (1 : Int) * 1527326377500000000 < (20672965220766358739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19145638843266358738 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20672965220766358739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20672965220766358739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1527326377500000000 * (20672965220766358739 : Int) = (1527326377500000000 : Int) * 1 * (20672965220766358739 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082P04AtanMagnitude) = N3.frac (1527326377500000000) (20672965220766358739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082P04AtanReduced = N3.frac (1527326377500000000) (20672965220766358739) := rfl
  have hInt14 : (20672965220766358739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20672965220766358739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1527326377500000000 : Int) * 20672965220766358739 = (1527326377500000000 : Int) * 20672965220766358739 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082P04AtanMagnitude) = q11EdgeS001G029082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082P04AtanIndex_exact : atIdx q11EdgeS001G029082P04AtanReduced = q11EdgeS001G029082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G029082P04AtanReduced = N3.frac (1527326377500000000) (20672965220766358739) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (20672965220766358739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20672965220766358738 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1527326377500000000 : Int) * 8 < (1 : Int) * 20672965220766358739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8454354200766358738 rfl
  have hBridge13 : q11EdgeS001G029082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082P04AtanIndex]
theorem q11EdgeS001G029082P04AtanRatio_exact : (q11EdgeS001G029082P04AtanReduced - (q11EdgeS001G029082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082P04AtanReduced * ((q11EdgeS001G029082P04AtanIndex : Rat) / 4)) = q11EdgeS001G029082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G029082P04AtanReduced = N3.frac (1527326377500000000) (20672965220766358739) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20672965220766358739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20672965220766358739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1527326377500000000 : Int) * 1 - (0 : Int) * 20672965220766358739) * (20672965220766358739 : Int) = (1527326377500000000 : Int) * 20672965220766358739 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082P04AtanReduced - ((q11EdgeS001G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1527326377500000000) (20672965220766358739) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20672965220766358739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1527326377500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20672965220766358739 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082P04AtanReduced * ((q11EdgeS001G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082P04AtanReduced * ((q11EdgeS001G029082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20672965220766358739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20672965220766358739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1527326377500000000 : Int) * 1 * (20672965220766358739 : Int) = (1527326377500000000 : Int) * 20672965220766358739 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P04AtanReduced - ((q11EdgeS001G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P04AtanReduced * ((q11EdgeS001G029082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1527326377500000000) (20672965220766358739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082P04AtanRatio = N3.frac (1527326377500000000) (20672965220766358739) := rfl
  have hInt35 : (20672965220766358739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20672965220766358739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1527326377500000000 : Int) * 20672965220766358739 = (1527326377500000000 : Int) * 20672965220766358739 := rfl
  have hBridge38 : ((q11EdgeS001G029082P04AtanReduced - ((q11EdgeS001G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P04AtanReduced * ((q11EdgeS001G029082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082P04AtanDown_exact : rdn q11EdgeS001G029082P04AtanRatio = q11EdgeS001G029082P04AtanDown := by
  have hBridge1 : q11EdgeS001G029082P04AtanRatio = N3.frac (1527326377500000000) (20672965220766358739) := rfl
  have hInt2 : 0 < (20672965220766358739 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81232328963 : Int) * 20672965220766358739 ≤ (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16295689389882142343 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 < ((81232328963 : Int)+1) * 20672965220766358739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4377275830884216395 rfl
  have hBridge5 : (rdn q11EdgeS001G029082P04AtanRatio) = N3.frac (81232328963) 1099511627776 := root129_rdn_cert (81232328963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81232328963 : Int) * 1099511627776 = (81232328963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082P04AtanRatio) = q11EdgeS001G029082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082P04AtanUp_exact : rup q11EdgeS001G029082P04AtanRatio = q11EdgeS001G029082P04AtanUp := by
  have hBridge1 : q11EdgeS001G029082P04AtanRatio = N3.frac (1527326377500000000) (20672965220766358739) := rfl
  have hInt2 : 0 < (20672965220766358739 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81232328964 : Int)-1) * 20672965220766358739 < (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16295689389882142342 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 ≤ (81232328964 : Int) * 20672965220766358739 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4377275830884216396 rfl
  have hBridge5 : (rup q11EdgeS001G029082P04AtanRatio) = N3.frac (81232328964) 1099511627776 := root129_rup_cert (81232328964 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P04AtanUp = N3.frac (20308082241) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81232328964 : Int) * 274877906944 = (20308082241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082P04AtanRatio) = q11EdgeS001G029082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082P04AtanH0 : Rat := ((8931269534940096229829381819970688561012608317139314434304294337280579764694531477411769606489612230860660162901201499673613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G029082P04AtanH1 : Rat := ((2459016791386924156381731027088800043796261271971446140536851982460496074937628592591257317461299483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G029082P04AtanH2 : Rat := ((1219671412699363898652665209447807347109795601481596414926701160783512054013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G029082P04AtanH3 : Rat := ((144077151012240878318483464883595665254920661764079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G029082P04AtanH4 : Rat := ((13238795794342143483869615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G029082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P04AtanP1 : Rat := ((6598691268753048655369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G029082P04AtanP2 : Rat := ((43542726460317718997692205513137058932526161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G029082P04AtanP3 : Rat := ((287325008911400872467791703898936271841061650666404284039465608409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G029082P04AtanP4 : Rat := ((1895969027598052834415415097226756326867955152281401664164780826472836396753716949397921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G029082P04AtanP5 : Rat := ((12510914268237479179113633625424715536199920705212222514764912908686015884273297548114568705450757023174087849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G029082P04AtanP6 : Rat := ((82555660745936590776682012465242908910988141305850968926076718277854639784289901998575196612563294917607586730405582559092531511281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G029082P04AtanH6_exact : hsum (-q11EdgeS001G029082P04AtanDown ^ 2) 6 0 = q11EdgeS001G029082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge8 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (-6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082P04AtanH5_exact : hsum (-q11EdgeS001G029082P04AtanDown ^ 2) 5 1 = q11EdgeS001G029082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge8 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (-6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6598691268753048655369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH6)) = q11EdgeS001G029082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P04AtanDown ^ 2) 5 0 q11EdgeS001G029082P04AtanH6 q11EdgeS001G029082P04AtanH5 q11EdgeS001G029082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_988551290e9d9ca1 : q11EdgeS001G029082P04AtanH4 = N3.frac (13238795794342143483869615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanH4_exact : hsum (-q11EdgeS001G029082P04AtanDown ^ 2) 4 2 = q11EdgeS001G029082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge8 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (-6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P04AtanH4 = N3.frac (13238795794342143483869615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_988551290e9d9ca1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6598691268753048655369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6598691268753048655369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH5) = N3.frac (-6598691268753048655369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6598691268753048655369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13238795794342143483869615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH5)) = N3.frac (13238795794342143483869615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13238795794342143483869615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13238795794342143483869615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH5)) = q11EdgeS001G029082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P04AtanDown ^ 2) 4 1 q11EdgeS001G029082P04AtanH5 q11EdgeS001G029082P04AtanH4 q11EdgeS001G029082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af7a572a2c0b3f3f : q11EdgeS001G029082P04AtanH3 = N3.frac (144077151012240878318483464883595665254920661764079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanH3_exact : hsum (-q11EdgeS001G029082P04AtanDown ^ 2) 3 3 = q11EdgeS001G029082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge8 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (-6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P04AtanH3 = N3.frac (144077151012240878318483464883595665254920661764079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af7a572a2c0b3f3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P04AtanH4 = N3.frac (13238795794342143483869615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_988551290e9d9ca1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6598691268753048655369 : Int) * (13238795794342143483869615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-87358726216930083383047650759479098716665712935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH4) = N3.frac (-87358726216930083383047650759479098716665712935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-87358726216930083383047650759479098716665712935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144077151012240878318483464883595665254920661764079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH4)) = N3.frac (144077151012240878318483464883595665254920661764079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144077151012240878318483464883595665254920661764079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144077151012240878318483464883595665254920661764079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH4)) = q11EdgeS001G029082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P04AtanDown ^ 2) 3 2 q11EdgeS001G029082P04AtanH4 q11EdgeS001G029082P04AtanH3 q11EdgeS001G029082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_530c52512564b334 : q11EdgeS001G029082P04AtanH2 = N3.frac (1219671412699363898652665209447807347109795601481596414926701160783512054013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanH2_exact : hsum (-q11EdgeS001G029082P04AtanDown ^ 2) 2 4 = q11EdgeS001G029082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge8 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (-6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P04AtanH2 = N3.frac (1219671412699363898652665209447807347109795601481596414926701160783512054013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_530c52512564b334
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P04AtanH3 = N3.frac (144077151012240878318483464883595665254920661764079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af7a572a2c0b3f3f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6598691268753048655369 : Int) * (144077151012240878318483464883595665254920661764079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-950720638411288349711991713407036871730147810641504610314387342454690151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH3) = N3.frac (-950720638411288349711991713407036871730147810641504610314387342454690151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-950720638411288349711991713407036871730147810641504610314387342454690151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219671412699363898652665209447807347109795601481596414926701160783512054013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH3)) = N3.frac (1219671412699363898652665209447807347109795601481596414926701160783512054013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219671412699363898652665209447807347109795601481596414926701160783512054013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219671412699363898652665209447807347109795601481596414926701160783512054013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH3)) = q11EdgeS001G029082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P04AtanDown ^ 2) 2 3 q11EdgeS001G029082P04AtanH3 q11EdgeS001G029082P04AtanH2 q11EdgeS001G029082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ff778c9a780887d0 : q11EdgeS001G029082P04AtanH1 = N3.frac (2459016791386924156381731027088800043796261271971446140536851982460496074937628592591257317461299483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanH1_exact : hsum (-q11EdgeS001G029082P04AtanDown ^ 2) 1 5 = q11EdgeS001G029082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge8 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (-6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P04AtanH1 = N3.frac (2459016791386924156381731027088800043796261271971446140536851982460496074937628592591257317461299483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff778c9a780887d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P04AtanH2 = N3.frac (1219671412699363898652665209447807347109795601481596414926701160783512054013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_530c52512564b334
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6598691268753048655369 : Int) * (1219671412699363898652665209447807347109795601481596414926701160783512054013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8048235101726988784519043537032648569862451350487808751981074574167708339011242685263892950445797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH2) = N3.frac (-8048235101726988784519043537032648569862451350487808751981074574167708339011242685263892950445797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8048235101726988784519043537032648569862451350487808751981074574167708339011242685263892950445797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459016791386924156381731027088800043796261271971446140536851982460496074937628592591257317461299483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH2)) = N3.frac (2459016791386924156381731027088800043796261271971446140536851982460496074937628592591257317461299483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459016791386924156381731027088800043796261271971446140536851982460496074937628592591257317461299483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459016791386924156381731027088800043796261271971446140536851982460496074937628592591257317461299483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH2)) = q11EdgeS001G029082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P04AtanDown ^ 2) 1 4 q11EdgeS001G029082P04AtanH2 q11EdgeS001G029082P04AtanH1 q11EdgeS001G029082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_089158f8e409d127 : q11EdgeS001G029082P04AtanH0 = N3.frac (8931269534940096229829381819970688561012608317139314434304294337280579764694531477411769606489612230860660162901201499673613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanH0_exact : hsum (-q11EdgeS001G029082P04AtanDown ^ 2) 0 6 = q11EdgeS001G029082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge8 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (-6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P04AtanH0 = N3.frac (8931269534940096229829381819970688561012608317139314434304294337280579764694531477411769606489612230860660162901201499673613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_089158f8e409d127
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P04AtanH1 = N3.frac (2459016791386924156381731027088800043796261271971446140536851982460496074937628592591257317461299483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff778c9a780887d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6598691268753048655369 : Int) * (2459016791386924156381731027088800043796261271971446140536851982460496074937628592591257317461299483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16226292631042033328378111019747583539822255013945037653940333132764245593823261979951542626065355064744327984368564874227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH1) = N3.frac (-16226292631042033328378111019747583539822255013945037653940333132764245593823261979951542626065355064744327984368564874227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16226292631042033328378111019747583539822255013945037653940333132764245593823261979951542626065355064744327984368564874227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931269534940096229829381819970688561012608317139314434304294337280579764694531477411769606489612230860660162901201499673613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH1)) = N3.frac (8931269534940096229829381819970688561012608317139314434304294337280579764694531477411769606489612230860660162901201499673613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931269534940096229829381819970688561012608317139314434304294337280579764694531477411769606489612230860660162901201499673613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931269534940096229829381819970688561012608317139314434304294337280579764694531477411769606489612230860660162901201499673613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P04AtanDown ^ 2)) * q11EdgeS001G029082P04AtanH1)) = q11EdgeS001G029082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P04AtanDown ^ 2) 0 5 q11EdgeS001G029082P04AtanH1 q11EdgeS001G029082P04AtanH0 q11EdgeS001G029082P04AtanH1_exact hBridge33
theorem q11EdgeS001G029082P04AtanP0_exact : (q11EdgeS001G029082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G029082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_993eaf390e859267 : q11EdgeS001G029082P04AtanP1 = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanP1_exact : (q11EdgeS001G029082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G029082P04AtanP1 = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_993eaf390e859267
  have hBridge2 : q11EdgeS001G029082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge10 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6598691268753048655369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P04AtanP0 * (q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6598691268753048655369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6598691268753048655369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P04AtanP0 * (q11EdgeS001G029082P04AtanDown ^ 2)) = q11EdgeS001G029082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04AtanDown ^ 2) 0 q11EdgeS001G029082P04AtanP0 q11EdgeS001G029082P04AtanP1 q11EdgeS001G029082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9738296130cf95c5 : q11EdgeS001G029082P04AtanP2 = N3.frac (43542726460317718997692205513137058932526161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanP2_exact : (q11EdgeS001G029082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G029082P04AtanP2 = N3.frac (43542726460317718997692205513137058932526161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9738296130cf95c5
  have hBridge2 : q11EdgeS001G029082P04AtanP1 = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_993eaf390e859267
  have hBridge3 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge10 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6598691268753048655369 : Int) * (6598691268753048655369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (43542726460317718997692205513137058932526161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P04AtanP1 * (q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (43542726460317718997692205513137058932526161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43542726460317718997692205513137058932526161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (43542726460317718997692205513137058932526161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P04AtanP1 * (q11EdgeS001G029082P04AtanDown ^ 2)) = q11EdgeS001G029082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04AtanDown ^ 2) 1 q11EdgeS001G029082P04AtanP1 q11EdgeS001G029082P04AtanP2 q11EdgeS001G029082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ace82814bfc14126 : q11EdgeS001G029082P04AtanP3 = N3.frac (287325008911400872467791703898936271841061650666404284039465608409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanP3_exact : (q11EdgeS001G029082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G029082P04AtanP3 = N3.frac (287325008911400872467791703898936271841061650666404284039465608409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ace82814bfc14126
  have hBridge2 : q11EdgeS001G029082P04AtanP2 = N3.frac (43542726460317718997692205513137058932526161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9738296130cf95c5
  have hBridge3 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge10 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43542726460317718997692205513137058932526161 : Int) * (6598691268753048655369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (287325008911400872467791703898936271841061650666404284039465608409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P04AtanP2 * (q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (287325008911400872467791703898936271841061650666404284039465608409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (287325008911400872467791703898936271841061650666404284039465608409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (287325008911400872467791703898936271841061650666404284039465608409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P04AtanP2 * (q11EdgeS001G029082P04AtanDown ^ 2)) = q11EdgeS001G029082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04AtanDown ^ 2) 2 q11EdgeS001G029082P04AtanP2 q11EdgeS001G029082P04AtanP3 q11EdgeS001G029082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_659c966396d65068 : q11EdgeS001G029082P04AtanP4 = N3.frac (1895969027598052834415415097226756326867955152281401664164780826472836396753716949397921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanP4_exact : (q11EdgeS001G029082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G029082P04AtanP4 = N3.frac (1895969027598052834415415097226756326867955152281401664164780826472836396753716949397921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_659c966396d65068
  have hBridge2 : q11EdgeS001G029082P04AtanP3 = N3.frac (287325008911400872467791703898936271841061650666404284039465608409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ace82814bfc14126
  have hBridge3 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge10 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (287325008911400872467791703898936271841061650666404284039465608409 : Int) * (6598691268753048655369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1895969027598052834415415097226756326867955152281401664164780826472836396753716949397921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P04AtanP3 * (q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (1895969027598052834415415097226756326867955152281401664164780826472836396753716949397921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1895969027598052834415415097226756326867955152281401664164780826472836396753716949397921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1895969027598052834415415097226756326867955152281401664164780826472836396753716949397921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P04AtanP3 * (q11EdgeS001G029082P04AtanDown ^ 2)) = q11EdgeS001G029082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04AtanDown ^ 2) 3 q11EdgeS001G029082P04AtanP3 q11EdgeS001G029082P04AtanP4 q11EdgeS001G029082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_34d35e7a429e4a0f : q11EdgeS001G029082P04AtanP5 = N3.frac (12510914268237479179113633625424715536199920705212222514764912908686015884273297548114568705450757023174087849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanP5_exact : (q11EdgeS001G029082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G029082P04AtanP5 = N3.frac (12510914268237479179113633625424715536199920705212222514764912908686015884273297548114568705450757023174087849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34d35e7a429e4a0f
  have hBridge2 : q11EdgeS001G029082P04AtanP4 = N3.frac (1895969027598052834415415097226756326867955152281401664164780826472836396753716949397921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_659c966396d65068
  have hBridge3 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge10 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1895969027598052834415415097226756326867955152281401664164780826472836396753716949397921 : Int) * (6598691268753048655369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12510914268237479179113633625424715536199920705212222514764912908686015884273297548114568705450757023174087849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P04AtanP4 * (q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (12510914268237479179113633625424715536199920705212222514764912908686015884273297548114568705450757023174087849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12510914268237479179113633625424715536199920705212222514764912908686015884273297548114568705450757023174087849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12510914268237479179113633625424715536199920705212222514764912908686015884273297548114568705450757023174087849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P04AtanP4 * (q11EdgeS001G029082P04AtanDown ^ 2)) = q11EdgeS001G029082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04AtanDown ^ 2) 4 q11EdgeS001G029082P04AtanP4 q11EdgeS001G029082P04AtanP5 q11EdgeS001G029082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2c4fab5b7ef2f9cb : q11EdgeS001G029082P04AtanP6 = N3.frac (82555660745936590776682012465242908910988141305850968926076718277854639784289901998575196612563294917607586730405582559092531511281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanP6_exact : (q11EdgeS001G029082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G029082P04AtanP6 = N3.frac (82555660745936590776682012465242908910988141305850968926076718277854639784289901998575196612563294917607586730405582559092531511281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2c4fab5b7ef2f9cb
  have hBridge2 : q11EdgeS001G029082P04AtanP5 = N3.frac (12510914268237479179113633625424715536199920705212222514764912908686015884273297548114568705450757023174087849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34d35e7a429e4a0f
  have hBridge3 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (81232328963 : Int) * (81232328963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6598691268753048655369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P04AtanDown ^ 2) = (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanDown) := pow_two q11EdgeS001G029082P04AtanDown
  have hBridge10 : (q11EdgeS001G029082P04AtanDown ^ 2) = N3.frac (6598691268753048655369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12510914268237479179113633625424715536199920705212222514764912908686015884273297548114568705450757023174087849 : Int) * (6598691268753048655369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (82555660745936590776682012465242908910988141305850968926076718277854639784289901998575196612563294917607586730405582559092531511281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P04AtanP5 * (q11EdgeS001G029082P04AtanDown ^ 2)) = N3.frac (82555660745936590776682012465242908910988141305850968926076718277854639784289901998575196612563294917607586730405582559092531511281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82555660745936590776682012465242908910988141305850968926076718277854639784289901998575196612563294917607586730405582559092531511281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (82555660745936590776682012465242908910988141305850968926076718277854639784289901998575196612563294917607586730405582559092531511281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P04AtanP5 * (q11EdgeS001G029082P04AtanDown ^ 2)) = q11EdgeS001G029082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P04AtanDown ^ 2) 5 q11EdgeS001G029082P04AtanP5 q11EdgeS001G029082P04AtanP6 q11EdgeS001G029082P04AtanP5_exact hBridge19
def q11EdgeS001G029082P04AtanSeries : QI := ⟨((11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477 : Rat) / (45045 * 2 ^ 520)), ((11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G029082P04AtanShifted : QI := ⟨((11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477 : Rat) / (45045 * 2 ^ 520)), ((11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G029082P04AtanPositive : QI := ⟨((4414796666680764642369813200712810770293101020461026022279325247656991721123753119748501119848800878146883557777976785244875967323781289946544382758079321619869259489642093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4414796666683447626495121901193681920863944385077907600625868806798359987825843939543381428333834100080485688967295711116591999508264726065229739904912379510533426755742655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G029082P04AtanValue : QI := ⟨((411505953031 : Rat) / 274877906944), ((823011906063 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7b13e160ff8cbf5c : q11EdgeS001G029082P04AtanSeries.lo = N3.frac (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ead4d7d43b526be7 : q11EdgeS001G029082P04AtanSeries.hi = N3.frac (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanSeries_exact : atser q11EdgeS001G029082P04AtanRatio = q11EdgeS001G029082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082P04AtanRatio q11EdgeS001G029082P04AtanDown q11EdgeS001G029082P04AtanUp q11EdgeS001G029082P04AtanH0 q11EdgeS001G029082P04AtanP6 q11EdgeS001G029082P04AtanSeries
    q11EdgeS001G029082P04AtanDown_exact q11EdgeS001G029082P04AtanUp_exact q11EdgeS001G029082P04AtanH0_exact q11EdgeS001G029082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P04AtanDown = N3.frac (81232328963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082P04AtanUp = N3.frac (20308082241) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G029082P04AtanH0 = N3.frac (8931269534940096229829381819970688561012608317139314434304294337280579764694531477411769606489612230860660162901201499673613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_089158f8e409d127
  have hBridge7 : q11EdgeS001G029082P04AtanP6 = N3.frac (82555660745936590776682012465242908910988141305850968926076718277854639784289901998575196612563294917607586730405582559092531511281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2c4fab5b7ef2f9cb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (81232328963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81232328963 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (81232328963 : Int) * (8931269534940096229829381819970688561012608317139314434304294337280579764694531477411769606489612230860660162901201499673613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (725507824919473919440376397362790616205797295208530621227700689649554130277027314180271272482329240379581446968139568689435868346753319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanH0) = N3.frac (725507824919473919440376397362790616205797295208530621227700689649554130277027314180271272482329240379581446968139568689435868346753319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (81232328963 : Int) * (82555660745936590776682012465242908910988141305850968926076718277854639784289901998575196612563294917607586730405582559092531511281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6706188591471747107510144906221478580360432779948814304455354808122162936853304678507291528524144831406285466228859876851859906480821737531603 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanP6) = N3.frac (6706188591471747107510144906221478580360432779948814304455354808122162936853304678507291528524144831406285466228859876851859906480821737531603) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6706188591471747107510144906221478580360432779948814304455354808122162936853304678507291528524144831406285466228859876851859906480821737531603 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6706188591471747107510144906221478580360432779948814304455354808122162936853304678507291528524144831406285466228859876851859906480821737531603 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanP6) / (13 : Rat)) = N3.frac (6706188591471747107510144906221478580360432779948814304455354808122162936853304678507291528524144831406285466228859876851859906480821737531603) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((725507824919473919440376397362790616205797295208530621227700689649554130277027314180271272482329240379581446968139568689435868346753319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6706188591471747107510144906221478580360432779948814304455354808122162936853304678507291528524144831406285466228859876851859906480821737531603 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanH0) - ((q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanP6) / (13 : Rat))) = N3.frac (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((725507824919473919440376397362790616205797295208530621227700689649554130277027314180271272482329240379581446968139568689435868346753319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6706188591471747107510144906221478580360432779948814304455354808122162936853304678507291528524144831406285466228859876851859906480821737531603 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11402106844408847843105909311731483162973401465225351503422761239881323776964424766211864047466440126125112725104364380884088221345650468322132772504070458380267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanH0) + ((q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanP6) / (13 : Rat))) = N3.frac (11402106844408847843105909311731483162973401465225351503422761239881323776964424766211864047466440126125112725104364380884088221345650468322132772504070458380267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20308082241 : Int) * 1099511627776 - (81232328963 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G029082P04AtanUp - q11EdgeS001G029082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11402106844408847843105909311731483162973401465225351503422761239881323776964424766211864047466440126125112725104364380884088221345650468322132772504070458380267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanH0) + ((q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P04AtanUp - q11EdgeS001G029082P04AtanDown)) = N3.frac (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082P04AtanSeries.lo = N3.frac (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b13e160ff8cbf5c
  have hBridge52 : q11EdgeS001G029082P04AtanSeries.hi = N3.frac (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ead4d7d43b526be7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanH0) - ((q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanP6) / (13 : Rat))) = q11EdgeS001G029082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanH0) + ((q11EdgeS001G029082P04AtanDown * q11EdgeS001G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P04AtanUp - q11EdgeS001G029082P04AtanDown)) = q11EdgeS001G029082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b250d1ee68ef4045 : q11EdgeS001G029082P04AtanShifted.lo = N3.frac (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46550d1d1ed0f03c : q11EdgeS001G029082P04AtanShifted.hi = N3.frac (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanShifted_exact : atanS q11EdgeS001G029082P04AtanReduced = q11EdgeS001G029082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082P04AtanReduced q11EdgeS001G029082P04AtanRatio q11EdgeS001G029082P04AtanIndex q11EdgeS001G029082P04AtanSeries q11EdgeS001G029082P04AtanShifted
    q11EdgeS001G029082P04AtanIndex_exact q11EdgeS001G029082P04AtanRatio_exact q11EdgeS001G029082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P04AtanSeries.lo = N3.frac (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b13e160ff8cbf5c
  have hBridge5 : q11EdgeS001G029082P04AtanSeries.hi = N3.frac (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ead4d7d43b526be7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082P04AtanSeries.lo) = N3.frac (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082P04AtanSeries.hi) = N3.frac (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082P04AtanShifted.lo = N3.frac (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b250d1ee68ef4045
  have hBridge17 : q11EdgeS001G029082P04AtanShifted.hi = N3.frac (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46550d1d1ed0f03c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082P04AtanSeries.lo) = q11EdgeS001G029082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082P04AtanSeries.hi) = q11EdgeS001G029082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2da5fb8f0dd15420 : q11EdgeS001G029082P04AtanPositive.lo = N3.frac (4414796666680764642369813200712810770293101020461026022279325247656991721123753119748501119848800878146883557777976785244875967323781289946544382758079321619869259489642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df5e3c209af7e9b3 : q11EdgeS001G029082P04AtanPositive.hi = N3.frac (4414796666683447626495121901193681920863944385077907600625868806798359987825843939543381428333834100080485688967295711116591999508264726065229739904912379510533426755742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P04AtanPositive_exact : atanP q11EdgeS001G029082P04AtanMagnitude = q11EdgeS001G029082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082P04AtanMagnitude q11EdgeS001G029082P04AtanReduced q11EdgeS001G029082P04AtanShifted q11EdgeS001G029082P04AtanPositive
    q11EdgeS001G029082P04AtanReduced_exact q11EdgeS001G029082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P04AtanMagnitude = N3.frac (20672965220766358739) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (1 : Int) * 1527326377500000000 < (20672965220766358739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19145638843266358738 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082P04AtanShifted.lo = N3.frac (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b250d1ee68ef4045
  have hBridge24 : q11EdgeS001G029082P04AtanShifted.hi = N3.frac (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46550d1d1ed0f03c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11402106844549467006554893181794067210189434641467797106759104865371774502210749636187000389824759314537607720945258784996451982673975922386606313315692299358187 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4414796666680764642369813200712810770293101020461026022279325247656991721123753119748501119848800878146883557777976785244875967323781289946544382758079321619869259489642093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P04AtanShifted.hi) = N3.frac (4414796666680764642369813200712810770293101020461026022279325247656991721123753119748501119848800878146883557777976785244875967323781289946544382758079321619869259489642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11402106844408801369218970412524028117669201350378789605623596194598193901355604479622711654065018070594820052780682735325807255346703884932980860409429364371477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4414796666683447626495121901193681920863944385077907600625868806798359987825843939543381428333834100080485688967295711116591999508264726065229739904912379510533426755742655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P04AtanShifted.lo) = N3.frac (4414796666683447626495121901193681920863944385077907600625868806798359987825843939543381428333834100080485688967295711116591999508264726065229739904912379510533426755742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082P04AtanPositive.lo = N3.frac (4414796666680764642369813200712810770293101020461026022279325247656991721123753119748501119848800878146883557777976785244875967323781289946544382758079321619869259489642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2da5fb8f0dd15420
  have hBridge46 : q11EdgeS001G029082P04AtanPositive.hi = N3.frac (4414796666683447626495121901193681920863944385077907600625868806798359987825843939543381428333834100080485688967295711116591999508264726065229739904912379510533426755742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df5e3c209af7e9b3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4414796666680764642369813200712810770293101020461026022279325247656991721123753119748501119848800878146883557777976785244875967323781289946544382758079321619869259489642093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4414796666680764642369813200712810770293101020461026022279325247656991721123753119748501119848800878146883557777976785244875967323781289946544382758079321619869259489642093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P04AtanShifted.hi) = q11EdgeS001G029082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4414796666683447626495121901193681920863944385077907600625868806798359987825843939543381428333834100080485688967295711116591999508264726065229739904912379510533426755742655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4414796666683447626495121901193681920863944385077907600625868806798359987825843939543381428333834100080485688967295711116591999508264726065229739904912379510533426755742655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P04AtanShifted.lo) = q11EdgeS001G029082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082P04AtanValue_exact : atanI q11EdgeS001G029082P04AtanArgument = q11EdgeS001G029082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082P04AtanArgument q11EdgeS001G029082P04AtanMagnitude q11EdgeS001G029082P04AtanPositive q11EdgeS001G029082P04AtanValue
    q11EdgeS001G029082P04AtanMagnitude_exact q11EdgeS001G029082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P04AtanArgument = N3.frac (20672965220766358739) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (0 : Int) * 1527326377500000000 ≤ (20672965220766358739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20672965220766358739 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P04AtanPositive.lo = N3.frac (4414796666680764642369813200712810770293101020461026022279325247656991721123753119748501119848800878146883557777976785244875967323781289946544382758079321619869259489642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2da5fb8f0dd15420
  have hBridge10 : q11EdgeS001G029082P04AtanPositive.hi = N3.frac (4414796666683447626495121901193681920863944385077907600625868806798359987825843939543381428333834100080485688967295711116591999508264726065229739904912379510533426755742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df5e3c209af7e9b3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1646023812124 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4414796666680764642369813200712810770293101020461026022279325247656991721123753119748501119848800878146883557777976785244875967323781289946544382758079321619869259489642093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1849681505727345712923414242455405905167698760399178755949380785258652644161641752370675860578954500009800048417161558403617033474497265994188718954961844160112748749737951232 rfl
  have hInt13 : (4414796666680764642369813200712810770293101020461026022279325247656991721123753119748501119848800878146883557777976785244875967323781289946544382758079321619869259489642093057 : Int) * 1099511627776 < ((1646023812124 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1099316092926288497771468355416578171064274058881018312896116408259154293019329554123662165597452555167433765313357309568586792947690884607554951550306994239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G029082P04AtanPositive.lo) = N3.frac (1646023812124) 1099511627776 := root129_rdn_cert (1646023812124 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1646023812126 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4414796666683447626495121901193681920863944385077907600625868806798359987825843939543381428333834100080485688967295711116591999508264726065229739904912379510533426755742655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1850656149989048326446404359249401263971872757955165021918231413228422242235800859344240216055292899943317244701016996028801183617757681082775573141492590265878453218101428223 rfl
  have hInt17 : (4414796666683447626495121901193681920863944385077907600625868806798359987825843939543381428333834100080485688967295711116591999508264726065229739904912379510533426755742655999 : Int) * 1099511627776 ≤ (1646023812126 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1098341448664585884248478238622582812260100061325032046927265780289384694945170447150097810121114155233916569029501871943402642804430469518968097363776248134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G029082P04AtanPositive.hi) = N3.frac (1646023812126) 1099511627776 := root129_rup_cert (1646023812126 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082P04AtanValue.lo = N3.frac (411505953031) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G029082P04AtanValue.hi = N3.frac (823011906063) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646023812124 : Int) * 274877906944 = (411505953031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082P04AtanPositive.lo) = q11EdgeS001G029082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646023812126 : Int) * 549755813888 = (823011906063 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082P04AtanPositive.hi) = q11EdgeS001G029082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082P04 : EV := ⟨⟨((-350338556747 : Rat) / 549755813888), ((-700677112121 : Rat) / 1099511627776)⟩, ⟨((1106058227653 : Rat) / 2199023255552), ((276514557329 : Rat) / 549755813888)⟩, ⟨((411505953031 : Rat) / 274877906944), ((823011906063 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G029082P04AtU_exact : edge q11EdgeS001G029082P04U q11EdgeS001G029082Y = q11EdgeS001G029082P04 := by
  refine q11Edge082_exact q11EdgeS001G029082P04U q11EdgeS001G029082Y q11EdgeS001G029082P04LogArgument q11EdgeS001G029082P04AtanArgument q11EdgeS001G029082P04LogValue q11EdgeS001G029082P04AtanValue q11EdgeS001G029082P04
    q11EdgeS001G029082P04LogArgument_exact q11EdgeS001G029082P04AtanArgument_exact q11EdgeS001G029082P04LogValue_exact q11EdgeS001G029082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P04U = N3.frac (20672965220766358739) (12535586291083805000) := rfl
  have hBridge5 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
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
  have hInt17 : 0 < (12535586291083805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12535586291083804999 rfl
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (20672965220766358739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20672965220766358739 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082P04LogValue.lo = N3.frac (1106058227653) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G029082P04LogValue.hi = N3.frac (276514557329) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1106058227653 : Int) * (2199023255552 : Int) = (1106058227653 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.lo) = N3.frac (1106058227653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (276514557329 : Int) * (549755813888 : Int) = (276514557329 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.hi) = N3.frac (276514557329) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082P04AtanValue.lo = N3.frac (411505953031) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G029082P04AtanValue.hi = N3.frac (823011906063) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1106058227653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1092965027899 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1092965027899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20672965220766358739 : Int) * (-1092965027899 : Int) * (27566045776072129981563535360000 : Int) = (-22594828009269959973331777459361 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.lo) - (1 : Rat))) = N3.frac (-22594828009269959973331777459361) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (411505953031 : Int) * (21535973262556351548096512 : Int) = (3928149353515764845015625 : Int) * 2507117258216761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082P04AtanValue.lo) = N3.frac (3928149353515764845015625) (21535973262556351548096512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-22594828009269959973331777459361 : Int) * 21535973262556351548096512 + (3928149353515764845015625 : Int) * 27566045776072129981563535360000) * (27566045776072129981563535360000 : Int) = (-17566796836769780971711777459361 : Int) * 27566045776072129981563535360000 * 21535973262556351548096512 := rfl
  have hBridge57 : ((q11EdgeS001G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P04AtanValue.lo)) = N3.frac (-17566796836769780971711777459361) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((276514557329 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-273241256559 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.hi) - (1 : Rat)) = N3.frac (-273241256559) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6891511444018032495390883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20672965220766358739 : Int) * (-273241256559 : Int) * (6891511444018032495390883840000 : Int) = (-5648706993722704702799330719101 : Int) * 12535586291083805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.hi) - (1 : Rat))) = N3.frac (-5648706993722704702799330719101) (6891511444018032495390883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (823011906063 : Int) * (43071946525112703096193024 : Int) = (7856298707041075479890625 : Int) * 2507117258216761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082P04AtanValue.hi) = N3.frac (7856298707041075479890625) (43071946525112703096193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6891511444018032495390883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6891511444018032495390883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5648706993722704702799330719101 : Int) * 43071946525112703096193024 + (7856298707041075479890625 : Int) * 6891511444018032495390883840000) * (6891511444018032495390883840000 : Int) = (-4391699200596132626016830719101 : Int) * 6891511444018032495390883840000 * 43071946525112703096193024 := rfl
  have hBridge77 : ((q11EdgeS001G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P04AtanValue.hi)) = N3.frac (-4391699200596132626016830719101) (6891511444018032495390883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-700677113494 : Int) * 27566045776072129981563535360000 ≤ (-17566796836769780971711777459361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14661482648505949558323349028864 rfl
  have hInt80 : (-17566796836769780971711777459361 : Int) * 1099511627776 < ((-700677113494 : Int)+1) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12904563127566180423240186331135 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P04AtanValue.lo))) = N3.frac (-700677113494) 1099511627776 := root129_rdn_cert (-700677113494 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6891511444018032495390883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-700677112121 : Int)-1) * 6891511444018032495390883840000 < (-4391699200596132626016830719101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257347760690773444976783130623 rfl
  have hInt84 : (-4391699200596132626016830719101 : Int) * 1099511627776 ≤ (-700677112121 : Int) * 6891511444018032495390883840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6634163683327259050414100709376 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P04AtanValue.hi))) = N3.frac (-700677112121) 1099511627776 := root129_rup_cert (-700677112121 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082P04.g.lo = N3.frac (-350338556747) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-700677113494 : Int) * 549755813888 = (-350338556747 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P04AtanValue.lo))) = q11EdgeS001G029082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082P04.g.hi = N3.frac (-700677112121) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-700677112121 : Int) * 1099511627776 = (-700677112121 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P04AtanValue.hi))) = q11EdgeS001G029082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082P04.l.lo = N3.frac (1106058227653) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1106058227653 : Int) * 2199023255552 = (1106058227653 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.lo) = q11EdgeS001G029082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082P04.l.hi = N3.frac (276514557329) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (276514557329 : Int) * 549755813888 = (276514557329 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P04LogValue.hi) = q11EdgeS001G029082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082P04.a.lo = N3.frac (411505953031) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (411505953031 : Int) * 274877906944 = (411505953031 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G029082P04AtanValue.lo = q11EdgeS001G029082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082P04.a.hi = N3.frac (823011906063) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (823011906063 : Int) * 549755813888 = (823011906063 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G029082P04AtanValue.hi = q11EdgeS001G029082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082P04_exact : edge (q11EdgeS001G029082X - pinnedEdge 4) q11EdgeS001G029082Y = q11EdgeS001G029082P04 := by
  rw [q11EdgeS001G029082P04U_exact]
  exact q11EdgeS001G029082P04AtU_exact

end Li2Lean.P0.Q11Data
end
