/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G023.Coordinates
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
def q11EdgeS004G023082F01U : Rat := ((1291872599531596711501 : Rat) / 365191213166096245000)
def q11EdgeS004G023082F01LogArgument : Rat := ((1755284185596876913897301435876677425673001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082F01AtanArgument : Rat := ((1291872599531596711501 : Rat) / 293852636837500000000)
theorem q11EdgeS004G023082F01U_exact : q11EdgeS004G023082X + frequencyEdge 1 = q11EdgeS004G023082F01U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 2 + (3 : Int) * 365191213166096245000) * (365191213166096245000 : Int) = (1291872599531596711501 : Int) * 365191213166096245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G023082X + frequencyEdge 1) = N3.frac (1291872599531596711501) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082F01U = N3.frac (1291872599531596711501) (365191213166096245000) := rfl
  have hInt9 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1291872599531596711501 : Int) * 365191213166096245000 = (1291872599531596711501 : Int) * 365191213166096245000 := rfl
  have hBridge12 : (q11EdgeS004G023082X + frequencyEdge 1) = q11EdgeS004G023082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082F01LogArgument_exact : q11EdgeS004G023082F01U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082F01LogArgument := by
  have hBridge1 : q11EdgeS004G023082F01U = N3.frac (1291872599531596711501) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1291872599531596711501 : Int) * (1291872599531596711501 : Int) * (133364622173725147400178332603100025000000 : Int) = (1668934813420525251895895185876677425673001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082F01U * q11EdgeS004G023082F01U) = N3.frac (1668934813420525251895895185876677425673001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01U ^ 2) = (q11EdgeS004G023082F01U * q11EdgeS004G023082F01U) := pow_two q11EdgeS004G023082F01U
  have hBridge8 : (q11EdgeS004G023082F01U ^ 2) = N3.frac (1668934813420525251895895185876677425673001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt10 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58770527367500000 : Int) * (58770527367500000 : Int) * (5334584886949005896007133304124001 : Int) = (3453974887054066480056250000000000 : Int) * 73038242633219249 * 73038242633219249 := rfl
  have hBridge14 : (q11EdgeS004G023082Y * q11EdgeS004G023082Y) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G023082Y ^ 2) = (q11EdgeS004G023082Y * q11EdgeS004G023082Y) := pow_two q11EdgeS004G023082Y
  have hBridge16 : (q11EdgeS004G023082Y ^ 2) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := hBridge15.trans hBridge14
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1668934813420525251895895185876677425673001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (1755284185596876913897301435876677425673001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082F01U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (1755284185596876913897301435876677425673001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082F01LogArgument = N3.frac (1755284185596876913897301435876677425673001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1755284185596876913897301435876677425673001 : Int) * 133364622173725147400178332603100025000000 = (1755284185596876913897301435876677425673001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082F01U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082F01AtanArgument_exact : q11EdgeS004G023082F01U / q11EdgeS004G023082Y = q11EdgeS004G023082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G023082F01U = N3.frac (1291872599531596711501) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1291872599531596711501 : Int) * 73038242633219249 * (293852636837500000000 : Int) = (1291872599531596711501 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082F01U / q11EdgeS004G023082Y) = N3.frac (1291872599531596711501) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082F01AtanArgument = N3.frac (1291872599531596711501) (293852636837500000000) := rfl
  have hInt10 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1291872599531596711501 : Int) * 293852636837500000000 = (1291872599531596711501 : Int) * 293852636837500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082F01U / q11EdgeS004G023082Y) = q11EdgeS004G023082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082F01LogK : Int := 4
def q11EdgeS004G023082F01LogDown : Rat := ((904454335723 : Rat) / 1099511627776)
def q11EdgeS004G023082F01LogUp : Rat := ((226113583931 : Rat) / 274877906944)
def q11EdgeS004G023082F01LogY : Rat := ((-195057292053 : Rat) / 2003965963499)
theorem q11EdgeS004G023082F01LogK_exact : logRed q11EdgeS004G023082F01LogArgument = q11EdgeS004G023082F01LogK := by
  have hBridge1 : q11EdgeS004G023082F01LogArgument = N3.frac (1755284185596876913897301435876677425673001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-40566696236635048890300616729365671672999 : Int) * 1755284185596876913897301435876677425673001 + (533920309640456663974508039778379149361967 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082F01LogArgument.num = (1755284185596876913897301435876677425673001 : Int) ∧ q11EdgeS004G023082F01LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (-40566696236635048890300616729365671672999) (533920309640456663974508039778379149361967) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1755284185596876913897301435876677425673001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1755284185596876913897301435876677425673001 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1755284185596876913897301435876677425673001 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 133364622173725147400178332603100025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (133364622173725147400178332603100025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 133364622173725147400178332603100025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2133833954779602358402853321649600400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1755284185596876913897301435876677425673001 : Int) * 1 * (2133833954779602358402853321649600400000000 : Int) = (1755284185596876913897301435876677425673001 : Int) * 133364622173725147400178332603100025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082F01LogArgument / pow2z (4 : Int)) = N3.frac (1755284185596876913897301435876677425673001) (2133833954779602358402853321649600400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2133833954779602358402853321649600400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2133833954779602358402853321649600399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1755284185596876913897301435876677425673001 : Int) * 3 ≤ (4 : Int) * 2133833954779602358402853321649600400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3269483262327778691919508978968369322980997 rfl
  have hBridge42 : (q11EdgeS004G023082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2133833954779602358402853321649600400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2133833954779602358402853321649600399999999 rfl
  have hInt45 : (2 : Int) * 2133833954779602358402853321649600400000000 ≤ (1755284185596876913897301435876677425673001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998184647231426024886197664330831477019003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G023082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1755284185596876913897301435876677425673001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G023082F01LogDown_exact : rdn (q11EdgeS004G023082F01LogArgument / pow2z q11EdgeS004G023082F01LogK) = q11EdgeS004G023082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G023082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G023082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F01LogArgument = N3.frac (1755284185596876913897301435876677425673001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2133833954779602358402853321649600400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1755284185596876913897301435876677425673001 : Int) * 1 * (2133833954779602358402853321649600400000000 : Int) = (1755284185596876913897301435876677425673001 : Int) * 133364622173725147400178332603100025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F01LogArgument / pow2z q11EdgeS004G023082F01LogK) = N3.frac (1755284185596876913897301435876677425673001) (2133833954779602358402853321649600400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2133833954779602358402853321649600400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (904454335723 : Int) * 2133833954779602358402853321649600400000000 ≤ (1755284185596876913897301435876677425673001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1725357801800429594114297545799492604875776 rfl
  have hInt18 : (1755284185596876913897301435876677425673001 : Int) * 1099511627776 < ((904454335723 : Int)+1) * 2133833954779602358402853321649600400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408476152979172764288555775850107795124223 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082F01LogArgument / pow2z q11EdgeS004G023082F01LogK)) = N3.frac (904454335723) 1099511627776 := root129_rdn_cert (904454335723 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082F01LogDown = N3.frac (904454335723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (904454335723 : Int) * 1099511627776 = (904454335723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082F01LogArgument / pow2z q11EdgeS004G023082F01LogK)) = q11EdgeS004G023082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082F01LogUp_exact : rup (q11EdgeS004G023082F01LogArgument / pow2z q11EdgeS004G023082F01LogK) = q11EdgeS004G023082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G023082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G023082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F01LogArgument = N3.frac (1755284185596876913897301435876677425673001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2133833954779602358402853321649600400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1755284185596876913897301435876677425673001 : Int) * 1 * (2133833954779602358402853321649600400000000 : Int) = (1755284185596876913897301435876677425673001 : Int) * 133364622173725147400178332603100025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F01LogArgument / pow2z q11EdgeS004G023082F01LogK) = N3.frac (1755284185596876913897301435876677425673001) (2133833954779602358402853321649600400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2133833954779602358402853321649600400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((904454335724 : Int)-1) * 2133833954779602358402853321649600400000000 < (1755284185596876913897301435876677425673001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1725357801800429594114297545799492604875775 rfl
  have hInt18 : (1755284185596876913897301435876677425673001 : Int) * 1099511627776 ≤ (904454335724 : Int) * 2133833954779602358402853321649600400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408476152979172764288555775850107795124224 rfl
  have hBridge19 : (rup (q11EdgeS004G023082F01LogArgument / pow2z q11EdgeS004G023082F01LogK)) = N3.frac (904454335724) 1099511627776 := root129_rup_cert (904454335724 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082F01LogUp = N3.frac (226113583931) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (904454335724 : Int) * 274877906944 = (226113583931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082F01LogArgument / pow2z q11EdgeS004G023082F01LogK)) = q11EdgeS004G023082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082F01LogY_exact : logCoordinate q11EdgeS004G023082F01LogDown = q11EdgeS004G023082F01LogY := by
  have hBridge1 : q11EdgeS004G023082F01LogDown = N3.frac (904454335723) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((904454335723 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-195057292053 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082F01LogDown - (1 : Rat)) = N3.frac (-195057292053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((904454335723 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2003965963499 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082F01LogDown + (1 : Rat)) = N3.frac (2003965963499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-195057292053 : Int) * 1099511627776 * (2003965963499 : Int) = (-195057292053 : Int) * 1099511627776 * (2003965963499 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082F01LogDown - (1 : Rat)) / (q11EdgeS004G023082F01LogDown + (1 : Rat))) = N3.frac (-195057292053) (2003965963499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082F01LogDown = ((q11EdgeS004G023082F01LogDown - (1 : Rat)) / (q11EdgeS004G023082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082F01LogDown = N3.frac (-195057292053) (2003965963499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt23 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-195057292053 : Int) * 2003965963499 = (-195057292053 : Int) * 2003965963499 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082F01LogDown = q11EdgeS004G023082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082F01LogH0 : Rat := ((403405056270184328442521666644408949493622196146387491483777307667794776736250383751315366144854823770329026282522949894891052 : Rat) / 402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385)
def q11EdgeS004G023082F01LogH1 : Rat := ((100707534642175219913102643271441725476784008020332260540349607257007122267408502367661716354854841089 : Rat) / 300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155)
def q11EdgeS004G023082F01LogH2 : Rat := ((5020922885729006120266002612367903074783101451707791908577127308938386291552 : Rat) / 24934621217442613584277541501439962661303725175276755912857373314382368065385)
def q11EdgeS004G023082F01LogH3 : Rat := ((178717544100579541913814397843401851824505161486855 : Rat) / 1241801239451980085725977565657798332176044982742077)
def q11EdgeS004G023082F01LogH4 : Rat := ((44517101536134673436146292 : Rat) / 397572078703385064631977099)
def q11EdgeS004G023082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082F01LogP1 : Rat := ((38047347183049336954809 : Rat) / 4015879582862475400323001)
def q11EdgeS004G023082F01LogP2 : Rat := ((1447600627667492315986142443041203825308226481 : Rat) / 16127288824051689425012695657893484833455129646001)
def q11EdgeS004G023082F01LogP3 : Rat := ((55077363663265215836058213650752647373752335638255542923389034097129 : Rat) / 64765249915435359959162445458285617302087597857861703669759411206187969001)
def q11EdgeS004G023082F01LogP4 : Rat := ((2095547577223317719723989839616061119125108725758168469596484165161297011061983213589643361 : Rat) / 260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001)
def q11EdgeS004G023082F01LogP5 : Rat := ((79730026209213460341572104625875836236970845666888628115761155280100871004177313862793796488024790892172083873049 : Rat) / 1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001)
def q11EdgeS004G023082F01LogP6 : Rat := ((3033515988095567555672599982801004923388423881321691316542657586960154765295324072239769035902796987749262814116409368664862976206042641 : Rat) / 4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001)
theorem q11EdgeS004G023082F01LogH6_exact : hsum (q11EdgeS004G023082F01LogY ^ 2) 6 0 = q11EdgeS004G023082F01LogH6 := by
  have hBridge1 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt2 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge6 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge8 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082F01LogH5_exact : hsum (q11EdgeS004G023082F01LogY ^ 2) 5 1 = q11EdgeS004G023082F01LogH5 := by
  have hBridge1 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt2 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge6 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge8 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38047347183049336954809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4015879582862475400323001 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH6)) = q11EdgeS004G023082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 5 0 q11EdgeS004G023082F01LogH6 q11EdgeS004G023082F01LogH5 q11EdgeS004G023082F01LogH6_exact hBridge32
theorem q11EdgeS004G023082F01LogH4_exact : hsum (q11EdgeS004G023082F01LogY ^ 2) 4 2 = q11EdgeS004G023082F01LogH4 := by
  have hBridge1 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt2 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge6 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge8 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F01LogH4 = N3.frac (44517101536134673436146292) (397572078703385064631977099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44174675411487229403553011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38047347183049336954809 : Int) * (1 : Int) * (44174675411487229403553011 : Int) = (38047347183049336954809 : Int) * 4015879582862475400323001 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH5) = N3.frac (38047347183049336954809) (44174675411487229403553011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44174675411487229403553011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (397572078703385064631977099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44174675411487229403553011 + (38047347183049336954809 : Int) * 9) * (397572078703385064631977099 : Int) = (44517101536134673436146292 : Int) * 9 * 44174675411487229403553011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH5)) = N3.frac (44517101536134673436146292) (397572078703385064631977099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (397572078703385064631977099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (397572078703385064631977099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44517101536134673436146292 : Int) * 397572078703385064631977099 = (44517101536134673436146292 : Int) * 397572078703385064631977099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH5)) = q11EdgeS004G023082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 4 1 q11EdgeS004G023082F01LogH5 q11EdgeS004G023082F01LogH4 q11EdgeS004G023082F01LogH5_exact hBridge32
theorem q11EdgeS004G023082F01LogH3_exact : hsum (q11EdgeS004G023082F01LogY ^ 2) 3 3 = q11EdgeS004G023082F01LogH3 := by
  have hBridge1 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt2 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge6 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge8 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F01LogH3 = N3.frac (178717544100579541913814397843401851824505161486855) (1241801239451980085725977565657798332176044982742077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F01LogH4 = N3.frac (44517101536134673436146292) (397572078703385064631977099) := rfl
  have hInt19 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (397572078703385064631977099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177400177064568583675139652236828333168006426106011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38047347183049336954809 : Int) * (44517101536134673436146292 : Int) * (177400177064568583675139652236828333168006426106011 : Int) = (188195290858708319810677943796216950928390768692 : Int) * 4015879582862475400323001 * 397572078703385064631977099 := rfl
  have hBridge23 : ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH4) = N3.frac (188195290858708319810677943796216950928390768692) (177400177064568583675139652236828333168006426106011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177400177064568583675139652236828333168006426106011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1241801239451980085725977565657798332176044982742077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177400177064568583675139652236828333168006426106011 + (188195290858708319810677943796216950928390768692 : Int) * 7) * (1241801239451980085725977565657798332176044982742077 : Int) = (178717544100579541913814397843401851824505161486855 : Int) * 7 * 177400177064568583675139652236828333168006426106011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH4)) = N3.frac (178717544100579541913814397843401851824505161486855) (1241801239451980085725977565657798332176044982742077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1241801239451980085725977565657798332176044982742077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1241801239451980085725977565657798332176044982742077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178717544100579541913814397843401851824505161486855 : Int) * 1241801239451980085725977565657798332176044982742077 = (178717544100579541913814397843401851824505161486855 : Int) * 1241801239451980085725977565657798332176044982742077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH4)) = q11EdgeS004G023082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 3 2 q11EdgeS004G023082F01LogH4 q11EdgeS004G023082F01LogH3 q11EdgeS004G023082F01LogH4_exact hBridge32
theorem q11EdgeS004G023082F01LogH2_exact : hsum (q11EdgeS004G023082F01LogY ^ 2) 2 4 = q11EdgeS004G023082F01LogH2 := by
  have hBridge1 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt2 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge6 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge8 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F01LogH2 = N3.frac (5020922885729006120266002612367903074783101451707791908577127308938386291552) (24934621217442613584277541501439962661303725175276755912857373314382368065385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F01LogH3 = N3.frac (178717544100579541913814397843401851824505161486855) (1241801239451980085725977565657798332176044982742077) := rfl
  have hInt19 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1241801239451980085725977565657798332176044982742077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4986924243488522716855508300287992532260745035055351182571474662876473613077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38047347183049336954809 : Int) * (178717544100579541913814397843401851824505161486855 : Int) * (4986924243488522716855508300287992532260745035055351182571474662876473613077 : Int) = (6799728448096680682098862415982108504471283330488145201130529212382535695 : Int) * 4015879582862475400323001 * 1241801239451980085725977565657798332176044982742077 := rfl
  have hBridge23 : ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH3) = N3.frac (6799728448096680682098862415982108504471283330488145201130529212382535695) (4986924243488522716855508300287992532260745035055351182571474662876473613077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4986924243488522716855508300287992532260745035055351182571474662876473613077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24934621217442613584277541501439962661303725175276755912857373314382368065385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4986924243488522716855508300287992532260745035055351182571474662876473613077 + (6799728448096680682098862415982108504471283330488145201130529212382535695 : Int) * 5) * (24934621217442613584277541501439962661303725175276755912857373314382368065385 : Int) = (5020922885729006120266002612367903074783101451707791908577127308938386291552 : Int) * 5 * 4986924243488522716855508300287992532260745035055351182571474662876473613077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH3)) = N3.frac (5020922885729006120266002612367903074783101451707791908577127308938386291552) (24934621217442613584277541501439962661303725175276755912857373314382368065385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24934621217442613584277541501439962661303725175276755912857373314382368065385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24934621217442613584277541501439962661303725175276755912857373314382368065385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5020922885729006120266002612367903074783101451707791908577127308938386291552 : Int) * 24934621217442613584277541501439962661303725175276755912857373314382368065385 = (5020922885729006120266002612367903074783101451707791908577127308938386291552 : Int) * 24934621217442613584277541501439962661303725175276755912857373314382368065385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH3)) = q11EdgeS004G023082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 2 3 q11EdgeS004G023082F01LogH3 q11EdgeS004G023082F01LogH2 q11EdgeS004G023082F01LogH3_exact hBridge32
theorem q11EdgeS004G023082F01LogH1_exact : hsum (q11EdgeS004G023082F01LogY ^ 2) 1 5 = q11EdgeS004G023082F01LogH1 := by
  have hBridge1 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt2 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge6 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge8 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F01LogH1 = N3.frac (100707534642175219913102643271441725476784008020332260540349607257007122267408502367661716354854841089) (300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F01LogH2 = N3.frac (5020922885729006120266002612367903074783101451707791908577127308938386291552) (24934621217442613584277541501439962661303725175276755912857373314382368065385) := rfl
  have hInt19 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24934621217442613584277541501439962661303725175276755912857373314382368065385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100134436253537271566232227852790757598178273986732899541242351473363414483468565557128973296487420385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38047347183049336954809 : Int) * (5020922885729006120266002612367903074783101451707791908577127308938386291552 : Int) * (100134436253537271566232227852790757598178273986732899541242351473363414483468565557128973296487420385 : Int) = (191032796212649448956805139550322626201911344533120333035751927881235927979978936844247686122473568 : Int) * 4015879582862475400323001 * 24934621217442613584277541501439962661303725175276755912857373314382368065385 := rfl
  have hBridge23 : ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH2) = N3.frac (191032796212649448956805139550322626201911344533120333035751927881235927979978936844247686122473568) (100134436253537271566232227852790757598178273986732899541242351473363414483468565557128973296487420385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100134436253537271566232227852790757598178273986732899541242351473363414483468565557128973296487420385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100134436253537271566232227852790757598178273986732899541242351473363414483468565557128973296487420385 + (191032796212649448956805139550322626201911344533120333035751927881235927979978936844247686122473568 : Int) * 3) * (300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155 : Int) = (100707534642175219913102643271441725476784008020332260540349607257007122267408502367661716354854841089 : Int) * 3 * 100134436253537271566232227852790757598178273986732899541242351473363414483468565557128973296487420385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH2)) = N3.frac (100707534642175219913102643271441725476784008020332260540349607257007122267408502367661716354854841089) (300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100707534642175219913102643271441725476784008020332260540349607257007122267408502367661716354854841089 : Int) * 300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155 = (100707534642175219913102643271441725476784008020332260540349607257007122267408502367661716354854841089 : Int) * 300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH2)) = q11EdgeS004G023082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 1 4 q11EdgeS004G023082F01LogH2 q11EdgeS004G023082F01LogH1 q11EdgeS004G023082F01LogH2_exact hBridge32
theorem q11EdgeS004G023082F01LogH0_exact : hsum (q11EdgeS004G023082F01LogY ^ 2) 0 6 = q11EdgeS004G023082F01LogH0 := by
  have hBridge1 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt2 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge6 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge8 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F01LogH0 = N3.frac (403405056270184328442521666644408949493622196146387491483777307667794776736250383751315366144854823770329026282522949894891052) (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F01LogH1 = N3.frac (100707534642175219913102643271441725476784008020332260540349607257007122267408502367661716354854841089) (300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155) := rfl
  have hInt19 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38047347183049336954809 : Int) * (100707534642175219913102643271441725476784008020332260540349607257007122267408502367661716354854841089 : Int) * (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 : Int) = (1277218178159936289812919386691284873395279642593987705458748571265496777635373771369467034981895687361425217263187623115667 : Int) * 4015879582862475400323001 * 300403308760611814698696683558372272794534821960198698623727054420090243450405696671386919889462261155 := rfl
  have hBridge23 : ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH1) = N3.frac (1277218178159936289812919386691284873395279642593987705458748571265496777635373771369467034981895687361425217263187623115667) (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 + (1277218178159936289812919386691284873395279642593987705458748571265496777635373771369467034981895687361425217263187623115667 : Int) * 1) * (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 : Int) = (403405056270184328442521666644408949493622196146387491483777307667794776736250383751315366144854823770329026282522949894891052 : Int) * 1 * 402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH1)) = N3.frac (403405056270184328442521666644408949493622196146387491483777307667794776736250383751315366144854823770329026282522949894891052) (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (403405056270184328442521666644408949493622196146387491483777307667794776736250383751315366144854823770329026282522949894891052 : Int) * 402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 = (403405056270184328442521666644408949493622196146387491483777307667794776736250383751315366144854823770329026282522949894891052 : Int) * 402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082F01LogY ^ 2) * q11EdgeS004G023082F01LogH1)) = q11EdgeS004G023082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 0 5 q11EdgeS004G023082F01LogH1 q11EdgeS004G023082F01LogH0 q11EdgeS004G023082F01LogH1_exact hBridge32
theorem q11EdgeS004G023082F01LogP0_exact : (q11EdgeS004G023082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082F01LogP0 := by
  have hBridge1 : q11EdgeS004G023082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082F01LogP1_exact : (q11EdgeS004G023082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082F01LogP1 := by
  have hBridge1 : q11EdgeS004G023082F01LogP1 = N3.frac (38047347183049336954809) (4015879582862475400323001) := rfl
  have hBridge2 : q11EdgeS004G023082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt4 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge8 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge10 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38047347183049336954809 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 1 * 4015879582862475400323001 := rfl
  have hBridge15 : (q11EdgeS004G023082F01LogP0 * (q11EdgeS004G023082F01LogY ^ 2)) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38047347183049336954809 : Int) * 4015879582862475400323001 = (38047347183049336954809 : Int) * 4015879582862475400323001 := rfl
  have hBridge19 : (q11EdgeS004G023082F01LogP0 * (q11EdgeS004G023082F01LogY ^ 2)) = q11EdgeS004G023082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 0 q11EdgeS004G023082F01LogP0 q11EdgeS004G023082F01LogP1 q11EdgeS004G023082F01LogP0_exact hBridge19
theorem q11EdgeS004G023082F01LogP2_exact : (q11EdgeS004G023082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082F01LogP2 := by
  have hBridge1 : q11EdgeS004G023082F01LogP2 = N3.frac (1447600627667492315986142443041203825308226481) (16127288824051689425012695657893484833455129646001) := rfl
  have hBridge2 : q11EdgeS004G023082F01LogP1 = N3.frac (38047347183049336954809) (4015879582862475400323001) := rfl
  have hBridge3 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt4 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge8 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge10 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge9.trans hBridge8
  have hInt11 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16127288824051689425012695657893484833455129646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38047347183049336954809 : Int) * (38047347183049336954809 : Int) * (16127288824051689425012695657893484833455129646001 : Int) = (1447600627667492315986142443041203825308226481 : Int) * 4015879582862475400323001 * 4015879582862475400323001 := rfl
  have hBridge15 : (q11EdgeS004G023082F01LogP1 * (q11EdgeS004G023082F01LogY ^ 2)) = N3.frac (1447600627667492315986142443041203825308226481) (16127288824051689425012695657893484833455129646001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16127288824051689425012695657893484833455129646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16127288824051689425012695657893484833455129646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1447600627667492315986142443041203825308226481 : Int) * 16127288824051689425012695657893484833455129646001 = (1447600627667492315986142443041203825308226481 : Int) * 16127288824051689425012695657893484833455129646001 := rfl
  have hBridge19 : (q11EdgeS004G023082F01LogP1 * (q11EdgeS004G023082F01LogY ^ 2)) = q11EdgeS004G023082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 1 q11EdgeS004G023082F01LogP1 q11EdgeS004G023082F01LogP2 q11EdgeS004G023082F01LogP1_exact hBridge19
theorem q11EdgeS004G023082F01LogP3_exact : (q11EdgeS004G023082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082F01LogP3 := by
  have hBridge1 : q11EdgeS004G023082F01LogP3 = N3.frac (55077363663265215836058213650752647373752335638255542923389034097129) (64765249915435359959162445458285617302087597857861703669759411206187969001) := rfl
  have hBridge2 : q11EdgeS004G023082F01LogP2 = N3.frac (1447600627667492315986142443041203825308226481) (16127288824051689425012695657893484833455129646001) := rfl
  have hBridge3 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt4 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge8 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge10 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge9.trans hBridge8
  have hInt11 : (16127288824051689425012695657893484833455129646001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64765249915435359959162445458285617302087597857861703669759411206187969001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1447600627667492315986142443041203825308226481 : Int) * (38047347183049336954809 : Int) * (64765249915435359959162445458285617302087597857861703669759411206187969001 : Int) = (55077363663265215836058213650752647373752335638255542923389034097129 : Int) * 16127288824051689425012695657893484833455129646001 * 4015879582862475400323001 := rfl
  have hBridge15 : (q11EdgeS004G023082F01LogP2 * (q11EdgeS004G023082F01LogY ^ 2)) = N3.frac (55077363663265215836058213650752647373752335638255542923389034097129) (64765249915435359959162445458285617302087597857861703669759411206187969001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64765249915435359959162445458285617302087597857861703669759411206187969001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64765249915435359959162445458285617302087597857861703669759411206187969001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55077363663265215836058213650752647373752335638255542923389034097129 : Int) * 64765249915435359959162445458285617302087597857861703669759411206187969001 = (55077363663265215836058213650752647373752335638255542923389034097129 : Int) * 64765249915435359959162445458285617302087597857861703669759411206187969001 := rfl
  have hBridge19 : (q11EdgeS004G023082F01LogP2 * (q11EdgeS004G023082F01LogY ^ 2)) = q11EdgeS004G023082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 2 q11EdgeS004G023082F01LogP2 q11EdgeS004G023082F01LogP3 q11EdgeS004G023082F01LogP2_exact hBridge19
theorem q11EdgeS004G023082F01LogP4_exact : (q11EdgeS004G023082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082F01LogP4 := by
  have hBridge1 : q11EdgeS004G023082F01LogP4 = N3.frac (2095547577223317719723989839616061119125108725758168469596484165161297011061983213589643361) (260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001) := rfl
  have hBridge2 : q11EdgeS004G023082F01LogP3 = N3.frac (55077363663265215836058213650752647373752335638255542923389034097129) (64765249915435359959162445458285617302087597857861703669759411206187969001) := rfl
  have hBridge3 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt4 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge8 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge10 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge9.trans hBridge8
  have hInt11 : (64765249915435359959162445458285617302087597857861703669759411206187969001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55077363663265215836058213650752647373752335638255542923389034097129 : Int) * (38047347183049336954809 : Int) * (260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001 : Int) = (2095547577223317719723989839616061119125108725758168469596484165161297011061983213589643361 : Int) * 64765249915435359959162445458285617302087597857861703669759411206187969001 * 4015879582862475400323001 := rfl
  have hBridge15 : (q11EdgeS004G023082F01LogP3 * (q11EdgeS004G023082F01LogY ^ 2)) = N3.frac (2095547577223317719723989839616061119125108725758168469596484165161297011061983213589643361) (260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2095547577223317719723989839616061119125108725758168469596484165161297011061983213589643361 : Int) * 260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001 = (2095547577223317719723989839616061119125108725758168469596484165161297011061983213589643361 : Int) * 260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001 := rfl
  have hBridge19 : (q11EdgeS004G023082F01LogP3 * (q11EdgeS004G023082F01LogY ^ 2)) = q11EdgeS004G023082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 3 q11EdgeS004G023082F01LogP3 q11EdgeS004G023082F01LogP4 q11EdgeS004G023082F01LogP3_exact hBridge19
theorem q11EdgeS004G023082F01LogP5_exact : (q11EdgeS004G023082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082F01LogP5 := by
  have hBridge1 : q11EdgeS004G023082F01LogP5 = N3.frac (79730026209213460341572104625875836236970845666888628115761155280100871004177313862793796488024790892172083873049) (1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001) := rfl
  have hBridge2 : q11EdgeS004G023082F01LogP4 = N3.frac (2095547577223317719723989839616061119125108725758168469596484165161297011061983213589643361) (260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001) := rfl
  have hBridge3 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt4 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge8 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge10 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge9.trans hBridge8
  have hInt11 : (260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2095547577223317719723989839616061119125108725758168469596484165161297011061983213589643361 : Int) * (38047347183049336954809 : Int) * (1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001 : Int) = (79730026209213460341572104625875836236970845666888628115761155280100871004177313862793796488024790892172083873049 : Int) * 260089444814382523548655137279975993761502010355150388418811302528216660996022248200334995575292001 * 4015879582862475400323001 := rfl
  have hBridge15 : (q11EdgeS004G023082F01LogP4 * (q11EdgeS004G023082F01LogY ^ 2)) = N3.frac (79730026209213460341572104625875836236970845666888628115761155280100871004177313862793796488024790892172083873049) (1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79730026209213460341572104625875836236970845666888628115761155280100871004177313862793796488024790892172083873049 : Int) * 1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001 = (79730026209213460341572104625875836236970845666888628115761155280100871004177313862793796488024790892172083873049 : Int) * 1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001 := rfl
  have hBridge19 : (q11EdgeS004G023082F01LogP4 * (q11EdgeS004G023082F01LogY ^ 2)) = q11EdgeS004G023082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 4 q11EdgeS004G023082F01LogP4 q11EdgeS004G023082F01LogP5 q11EdgeS004G023082F01LogP4_exact hBridge19
theorem q11EdgeS004G023082F01LogP6_exact : (q11EdgeS004G023082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082F01LogP6 := by
  have hBridge1 : q11EdgeS004G023082F01LogP6 = N3.frac (3033515988095567555672599982801004923388423881321691316542657586960154765295324072239769035902796987749262814116409368664862976206042641) (4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001) := rfl
  have hBridge2 : q11EdgeS004G023082F01LogP5 = N3.frac (79730026209213460341572104625875836236970845666888628115761155280100871004177313862793796488024790892172083873049) (1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001) := rfl
  have hBridge3 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hInt4 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge8 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge10 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge9.trans hBridge8
  have hInt11 : (1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79730026209213460341572104625875836236970845666888628115761155280100871004177313862793796488024790892172083873049 : Int) * (38047347183049336954809 : Int) * (4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001 : Int) = (3033515988095567555672599982801004923388423881321691316542657586960154765295324072239769035902796987749262814116409368664862976206042641 : Int) * 1044487891148115304292749992877188739273316666243619490333294958692283844048350675272586750934734878137578184585090291615001 * 4015879582862475400323001 := rfl
  have hBridge15 : (q11EdgeS004G023082F01LogP5 * (q11EdgeS004G023082F01LogY ^ 2)) = N3.frac (3033515988095567555672599982801004923388423881321691316542657586960154765295324072239769035902796987749262814116409368664862976206042641) (4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3033515988095567555672599982801004923388423881321691316542657586960154765295324072239769035902796987749262814116409368664862976206042641 : Int) * 4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001 = (3033515988095567555672599982801004923388423881321691316542657586960154765295324072239769035902796987749262814116409368664862976206042641 : Int) * 4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001 := rfl
  have hBridge19 : (q11EdgeS004G023082F01LogP5 * (q11EdgeS004G023082F01LogY ^ 2)) = q11EdgeS004G023082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01LogY ^ 2) 5 q11EdgeS004G023082F01LogP5 q11EdgeS004G023082F01LogP6 q11EdgeS004G023082F01LogP5_exact hBridge19
def q11EdgeS004G023082F01LogPositive : QI := ⟨((354221298605 : Rat) / 137438953472), ((2833770388843 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082F01LogPositive_exact : logPos q11EdgeS004G023082F01LogArgument q11EdgeS004G023082F01LogK = q11EdgeS004G023082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082F01LogArgument q11EdgeS004G023082F01LogK q11EdgeS004G023082F01LogDown q11EdgeS004G023082F01LogUp q11EdgeS004G023082F01LogY q11EdgeS004G023082F01LogH0 q11EdgeS004G023082F01LogP6 q11EdgeS004G023082F01LogPositive
    q11EdgeS004G023082F01LogDown_exact q11EdgeS004G023082F01LogUp_exact q11EdgeS004G023082F01LogY_exact q11EdgeS004G023082F01LogH0_exact q11EdgeS004G023082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F01LogDown = N3.frac (904454335723) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082F01LogUp = N3.frac (226113583931) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G023082F01LogY = N3.frac (-195057292053) (2003965963499) := rfl
  have hBridge7 : q11EdgeS004G023082F01LogH0 = N3.frac (403405056270184328442521666644408949493622196146387491483777307667794776736250383751315366144854823770329026282522949894891052) (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385) := rfl
  have hBridge8 : q11EdgeS004G023082F01LogP6 = N3.frac (3033515988095567555672599982801004923388423881321691316542657586960154765295324072239769035902796987749262814116409368664862976206042641) (4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (904454335723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 904454335722 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2003965963499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2003965963498 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-195057292053 : Int) * 1 < (0 : Int) * 2003965963499 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195057292052 rfl
  have hBridge16 : q11EdgeS004G023082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G023082F01LogY) = N3.frac (195057292053) (2003965963499) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-195057292053) (2003965963499))
  have hInt18 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-195057292053 : Int) * (403405056270184328442521666644408949493622196146387491483777307667794776736250383751315366144854823770329026282522949894891052 : Int) * (805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115 : Int) = (-78687097876550243429156623354438784960944391174569156067257200613371082068310721255513647097023576063454915475493191927322849582580409756 : Int) * 2003965963499 * 402127838092024392152708747257717664620226916503793503778318559096529279958615009979945899109872928082967601065259762271775385 := rfl
  have hBridge22 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogH0) = N3.frac (-78687097876550243429156623354438784960944391174569156067257200613371082068310721255513647097023576063454915475493191927322849582580409756) (805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78687097876550243429156623354438784960944391174569156067257200613371082068310721255513647097023576063454915475493191927322849582580409756 : Int) * (805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115 : Int) = (-157374195753100486858313246708877569921888782349138312134514401226742164136621442511027294194047152126909830950986383854645699165160819512 : Int) * 1 * 805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogH0)) = N3.frac (-157374195753100486858313246708877569921888782349138312134514401226742164136621442511027294194047152126909830950986383854645699165160819512) (805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8405710576220933487269888078961941722554047980847043589928922859758323149555228218997469603749761295306553675458636270157958571102416187076072488272556392025499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195057292053 : Int) * (3033515988095567555672599982801004923388423881321691316542657586960154765295324072239769035902796987749262814116409368664862976206042641 : Int) * (8405710576220933487269888078961941722554047980847043589928922859758323149555228218997469603749761295306553675458636270157958571102416187076072488272556392025499 : Int) = (591709414037401991981621671695058394323266687378324954774775231172463152528289696354153898677358114558976619868557113363367524229048849328908431973 : Int) * 2003965963499 * 4194537596608799900341469486670891350216646966617634490025878373282236152075499287864798659309976895206815049458220543877723795305515382757336938001 := rfl
  have hBridge32 : ((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) = N3.frac (591709414037401991981621671695058394323266687378324954774775231172463152528289696354153898677358114558976619868557113363367524229048849328908431973) (8405710576220933487269888078961941722554047980847043589928922859758323149555228218997469603749761295306553675458636270157958571102416187076072488272556392025499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2003965963499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-195057292053 : Int) * (-195057292053 : Int) * (4015879582862475400323001 : Int) = (38047347183049336954809 : Int) * 2003965963499 * 2003965963499 := rfl
  have hBridge37 : (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) = N3.frac (38047347183049336954809) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G023082F01LogY ^ 2) = (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogY) := pow_two q11EdgeS004G023082F01LogY
  have hBridge39 : (q11EdgeS004G023082F01LogY ^ 2) = N3.frac (38047347183049336954809) (4015879582862475400323001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4015879582862475400323001 - (38047347183049336954809 : Int) * 1) * (4015879582862475400323001 : Int) = (3977832235679426063368192 : Int) * 1 * 4015879582862475400323001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2)) = N3.frac (3977832235679426063368192) (4015879582862475400323001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8405710576220933487269888078961941722554047980847043589928922859758323149555228218997469603749761295306553675458636270157958571102416187076072488272556392025499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4015879582862475400323001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8326072982011560581148009426330711569678186437427011246700264376292794941181234449936195493899271113809492110683659019196341746756767645422399860393577239543808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3977832235679426063368192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (591709414037401991981621671695058394323266687378324954774775231172463152528289696354153898677358114558976619868557113363367524229048849328908431973 : Int) * 4015879582862475400323001 * (8326072982011560581148009426330711569678186437427011246700264376292794941181234449936195493899271113809492110683659019196341746756767645422399860393577239543808 : Int) = (591709414037401991981621671695058394323266687378324954774775231172463152528289696354153898677358114558976619868557113363367524229048849328908431973 : Int) * 8405710576220933487269888078961941722554047980847043589928922859758323149555228218997469603749761295306553675458636270157958571102416187076072488272556392025499 * (3977832235679426063368192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) / ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2))) = N3.frac (591709414037401991981621671695058394323266687378324954774775231172463152528289696354153898677358114558976619868557113363367524229048849328908431973) (8326072982011560581148009426330711569678186437427011246700264376292794941181234449936195493899271113809492110683659019196341746756767645422399860393577239543808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8326072982011560581148009426330711569678186437427011246700264376292794941181234449936195493899271113809492110683659019196341746756767645422399860393577239543808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4163036491005780290574004713165355784839093218713505623350132188146397470590617224968097746949635556904746055341829509598170873378383822711199930196788619771904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (591709414037401991981621671695058394323266687378324954774775231172463152528289696354153898677358114558976619868557113363367524229048849328908431973 : Int) * (4163036491005780290574004713165355784839093218713505623350132188146397470590617224968097746949635556904746055341829509598170873378383822711199930196788619771904 : Int) = (591709414037401991981621671695058394323266687378324954774775231172463152528289696354153898677358114558976619868557113363367524229048849328908431973 : Int) * 1 * 8326072982011560581148009426330711569678186437427011246700264376292794941181234449936195493899271113809492110683659019196341746756767645422399860393577239543808 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) / ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2)))) = N3.frac (591709414037401991981621671695058394323266687378324954774775231172463152528289696354153898677358114558976619868557113363367524229048849328908431973) (4163036491005780290574004713165355784839093218713505623350132188146397470590617224968097746949635556904746055341829509598170873378383822711199930196788619771904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G023082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G023082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G023082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G023082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((226113583931 : Int) * 1099511627776 - (904454335723 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G023082F01LogUp - q11EdgeS004G023082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (904454335723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (904454335723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (904454335723 : Int) = (1 : Int) * 1099511627776 * (904454335723 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G023082F01LogUp - q11EdgeS004G023082F01LogDown) / q11EdgeS004G023082F01LogDown) = N3.frac (1) (904454335723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4163036491005780290574004713165355784839093218713505623350132188146397470590617224968097746949635556904746055341829509598170873378383822711199930196788619771904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157374195753100486858313246708877569921888782349138312134514401226742164136621442511027294194047152126909830950986383854645699165160819512 : Int) * 4163036491005780290574004713165355784839093218713505623350132188146397470590617224968097746949635556904746055341829509598170873378383822711199930196788619771904 - (591709414037401991981621671695058394323266687378324954774775231172463152528289696354153898677358114558976619868557113363367524229048849328908431973 : Int) * 805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115) * (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 : Int) = (-313004074465631482182132706866079644740228645445100740485731680446673640464017719975965824290270418041588339176643893287663707423526680047692124281946946603190757 : Int) * 805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115 * 4163036491005780290574004713165355784839093218713505623350132188146397470590617224968097746949635556904746055341829509598170873378383822711199930196788619771904 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) / ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2))))) = N3.frac (-313004074465631482182132706866079644740228645445100740485731680446673640464017719975965824290270418041588339176643893287663707423526680047692124281946946603190757) (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G023082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-313004074465631482182132706866079644740228645445100740485731680446673640464017719975965824290270418041588339176643893287663707423526680047692124281946946603190757 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040) * (152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000 : Int) = (393945247197147235795716610929912121259330628159218730327085432512416936416481024284468998411416768634209552874141164477031053495315524123365775976915357926867483767710728629547 : Int) * 1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) / ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2))))) + ((q11EdgeS004G023082F01LogK : Rat) * L2.lo)) = N3.frac (393945247197147235795716610929912121259330628159218730327085432512416936416481024284468998411416768634209552874141164477031053495315524123365775976915357926867483767710728629547) (152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4163036491005780290574004713165355784839093218713505623350132188146397470590617224968097746949635556904746055341829509598170873378383822711199930196788619771904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157374195753100486858313246708877569921888782349138312134514401226742164136621442511027294194047152126909830950986383854645699165160819512 : Int) * 4163036491005780290574004713165355784839093218713505623350132188146397470590617224968097746949635556904746055341829509598170873378383822711199930196788619771904 + (591709414037401991981621671695058394323266687378324954774775231172463152528289696354153898677358114558976619868557113363367524229048849328908431973 : Int) * 805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115) * (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 : Int) = (-313004074465175865933323907332253796053023450481471825136450370231497063536014923348519041224077719539606773428433481290364918446236887054035756667963687110571547 : Int) * 805850500511853534847712799441037453844385176655538373287655248186029669459130639320065784377610348789240503679943938277674048494836672115 * 4163036491005780290574004713165355784839093218713505623350132188146397470590617224968097746949635556904746055341829509598170873378383822711199930196788619771904 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) / ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2))))) = N3.frac (-313004074465175865933323907332253796053023450481471825136450370231497063536014923348519041224077719539606773428433481290364918446236887054035756667963687110571547) (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (904454335723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-313004074465175865933323907332253796053023450481471825136450370231497063536014923348519041224077719539606773428433481290364918446236887054035756667963687110571547 : Int) * 904454335723 + (1 : Int) * 1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040) * (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 : Int) = (-313004074463403781942200122529687179572255520653850580307285457606578781658776261842259761298588437378725916257140839416453147890836668120156337003786842233239067 : Int) * 1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 * 904454335723 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) / ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2))))) + ((q11EdgeS004G023082F01LogUp - q11EdgeS004G023082F01LogDown) / q11EdgeS004G023082F01LogDown)) = N3.frac (-313004074463403781942200122529687179572255520653850580307285457606578781658776261842259761298588437378725916257140839416453147890836668120156337003786842233239067) (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G023082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-313004074463403781942200122529687179572255520653850580307285457606578781658776261842259761298588437378725916257140839416453147890836668120156337003786842233239067 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040) * (152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000 : Int) = (393945247197359685846675593448350590842408735234864635639346863862830607668273995104271427142990973192516560992752070375014973445602048836149300530515937709060375641309118681813 : Int) * 1602769049037225411870991814568661977163050889204699664989800892436363026177387631612717632575609689408327231306604361195295786250677771743811973125763618612183040 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) / ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2))))) + ((q11EdgeS004G023082F01LogUp - q11EdgeS004G023082F01LogDown) / q11EdgeS004G023082F01LogDown)) + ((q11EdgeS004G023082F01LogK : Rat) * L2.hi)) = N3.frac (393945247197359685846675593448350590842408735234864635639346863862830607668273995104271427142990973192516560992752070375014973445602048836149300530515937709060375641309118681813) (152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2833770388840 : Int) * 152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000 ≤ (393945247197147235795716610929912121259330628159218730327085432512416936416481024284468998411416768634209552874141164477031053495315524123365775976915357926867483767710728629547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150422354662461349313028083360069984751091685218335009479877336086739021280818407998881426638855641189942532264113590515975765023160902698150502748272626720880704572227659497472 rfl
  have hInt115 : (393945247197147235795716610929912121259330628159218730327085432512416936416481024284468998411416768634209552874141164477031053495315524123365775976915357926867483767710728629547 : Int) * 1099511627776 < ((2833770388840 : Int)+1) * 152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2429613057305783624497838897225812326378225327462306593521339110515448226149864364086792410179401516387503070149673300409102287427721468701682799152034783119295427772340502527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) / ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2))))) + ((q11EdgeS004G023082F01LogK : Rat) * L2.lo))) = N3.frac (2833770388840) 1099511627776 := root129_rdn_cert (2833770388840 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2833770388843 : Int)-1) * 152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000 < (393945247197359685846675593448350590842408735234864635639346863862830607668273995104271427142990973192516560992752070375014973445602048836149300530515937709060375641309118681813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78309720573932102094985863833951965888404380600472333090093514715254986902719452644329609377323155019606885473845884096023814952647612208283369709685386469808989432183036837887 rfl
  have hInt119 : (393945247197359685846675593448350590842408735234864635639346863862830607668273995104271427142990973192516560992752070375014973445602048836149300530515937709060375641309118681813 : Int) * 1099511627776 ≤ (2833770388843 : Int) * 152851967719767132937525922257295797077469910545797316073398675197254469506968272362968219049035042706330035334263263816384867310588624166852185547424661504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74542247145835030842540058423343831189065529945324982983305160481999482604248819718638609671711887686723149860417379720361052357941011958568815837739275034191010567816963162112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) / ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2))))) + ((q11EdgeS004G023082F01LogUp - q11EdgeS004G023082F01LogDown) / q11EdgeS004G023082F01LogDown)) + ((q11EdgeS004G023082F01LogK : Rat) * L2.hi))) = N3.frac (2833770388843) 1099511627776 := root129_rup_cert (2833770388843 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G023082F01LogPositive.lo = N3.frac (354221298605) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G023082F01LogPositive.hi = N3.frac (2833770388843) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2833770388840 : Int) * 137438953472 = (354221298605 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) / ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2))))) + ((q11EdgeS004G023082F01LogK : Rat) * L2.lo))) = q11EdgeS004G023082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2833770388843 : Int) * 1099511627776 = (2833770388843 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G023082F01LogY * q11EdgeS004G023082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F01LogY) * q11EdgeS004G023082F01LogP6) / ((1 : Rat) - (q11EdgeS004G023082F01LogY ^ 2))))) + ((q11EdgeS004G023082F01LogUp - q11EdgeS004G023082F01LogDown) / q11EdgeS004G023082F01LogDown)) + ((q11EdgeS004G023082F01LogK : Rat) * L2.hi))) = q11EdgeS004G023082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G023082F01LogValue : QI := ⟨((354221298605 : Rat) / 137438953472), ((2833770388843 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082F01LogValue_exact : logI q11EdgeS004G023082F01LogArgument = q11EdgeS004G023082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082F01LogArgument q11EdgeS004G023082F01LogK q11EdgeS004G023082F01LogPositive q11EdgeS004G023082F01LogValue q11EdgeS004G023082F01LogK_exact q11EdgeS004G023082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F01LogArgument = N3.frac (1755284185596876913897301435876677425673001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (1755284185596876913897301435876677425673001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1755284185596876913897301435876677425673000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082F01LogPositive.lo = N3.frac (354221298605) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G023082F01LogPositive.hi = N3.frac (2833770388843) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G023082F01LogValue.lo = N3.frac (354221298605) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G023082F01LogValue.hi = N3.frac (2833770388843) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (354221298605 : Int) * 137438953472 = (354221298605 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G023082F01LogPositive.lo = q11EdgeS004G023082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2833770388843 : Int) * 1099511627776 = (2833770388843 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G023082F01LogPositive.hi = q11EdgeS004G023082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082F01AtanMagnitude : Rat := ((1291872599531596711501 : Rat) / 293852636837500000000)
def q11EdgeS004G023082F01AtanReduced : Rat := ((293852636837500000000 : Rat) / 1291872599531596711501)
def q11EdgeS004G023082F01AtanRatio : Rat := ((-116462052181596711501 : Rat) / 5461343034963886846004)
def q11EdgeS004G023082F01AtanDown : Rat := ((-5861716603 : Rat) / 274877906944)
def q11EdgeS004G023082F01AtanUp : Rat := ((-23446866411 : Rat) / 1099511627776)
def q11EdgeS004G023082F01AtanIndex : Nat := 1
theorem q11EdgeS004G023082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082F01AtanArgument = q11EdgeS004G023082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082F01AtanArgument = N3.frac (1291872599531596711501) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (0 : Int) * 293852636837500000000 ≤ (1291872599531596711501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1291872599531596711501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082F01AtanMagnitude = N3.frac (1291872599531596711501) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1291872599531596711501 : Int) * 293852636837500000000 = (1291872599531596711501 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082F01AtanArgument = q11EdgeS004G023082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082F01AtanMagnitude = q11EdgeS004G023082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G023082F01AtanMagnitude = N3.frac (1291872599531596711501) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (1 : Int) * 293852636837500000000 < (1291872599531596711501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998019962694096711500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1291872599531596711501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1291872599531596711501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293852636837500000000 * (1291872599531596711501 : Int) = (293852636837500000000 : Int) * 1 * (1291872599531596711501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082F01AtanMagnitude) = N3.frac (293852636837500000000) (1291872599531596711501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082F01AtanReduced = N3.frac (293852636837500000000) (1291872599531596711501) := rfl
  have hInt14 : (1291872599531596711501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1291872599531596711501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293852636837500000000 : Int) * 1291872599531596711501 = (293852636837500000000 : Int) * 1291872599531596711501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082F01AtanMagnitude) = q11EdgeS004G023082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082F01AtanIndex_exact : atIdx q11EdgeS004G023082F01AtanReduced = q11EdgeS004G023082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G023082F01AtanReduced = N3.frac (293852636837500000000) (1291872599531596711501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1291872599531596711501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1291872599531596711500 rfl
  have hInt12 : (1 : Int) * 1291872599531596711501 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1058948495168403288499 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1291872599531596711501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1291872599531596711500 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (293852636837500000000 : Int) * 8 < (3 : Int) * 1291872599531596711501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1524796703894790134502 rfl
  have hBridge25 : q11EdgeS004G023082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G023082F01AtanIndex]
theorem q11EdgeS004G023082F01AtanRatio_exact : (q11EdgeS004G023082F01AtanReduced - (q11EdgeS004G023082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082F01AtanReduced * ((q11EdgeS004G023082F01AtanIndex : Rat) / 4)) = q11EdgeS004G023082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G023082F01AtanReduced = N3.frac (293852636837500000000) (1291872599531596711501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G023082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G023082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G023082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1291872599531596711501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5167490398126386846004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293852636837500000000 : Int) * 4 - (1 : Int) * 1291872599531596711501) * (5167490398126386846004 : Int) = (-116462052181596711501 : Int) * 1291872599531596711501 * 4 := rfl
  have hBridge16 : (q11EdgeS004G023082F01AtanReduced - ((q11EdgeS004G023082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-116462052181596711501) (5167490398126386846004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1291872599531596711501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1291872599531596711501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293852636837500000000 : Int) * (1 : Int) * (1291872599531596711501 : Int) = (73463159209375000000 : Int) * 1291872599531596711501 * 4 := rfl
  have hBridge22 : (q11EdgeS004G023082F01AtanReduced * ((q11EdgeS004G023082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (73463159209375000000) (1291872599531596711501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1291872599531596711501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1291872599531596711501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1291872599531596711501 + (73463159209375000000 : Int) * 1) * (1291872599531596711501 : Int) = (1365335758740971711501 : Int) * 1 * 1291872599531596711501 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082F01AtanReduced * ((q11EdgeS004G023082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1365335758740971711501) (1291872599531596711501) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5167490398126386846004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1291872599531596711501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5461343034963886846004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1365335758740971711501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-116462052181596711501 : Int) * 1291872599531596711501 * (5461343034963886846004 : Int) = (-116462052181596711501 : Int) * 5167490398126386846004 * (1365335758740971711501 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082F01AtanReduced - ((q11EdgeS004G023082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082F01AtanReduced * ((q11EdgeS004G023082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-116462052181596711501) (5461343034963886846004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082F01AtanRatio = N3.frac (-116462052181596711501) (5461343034963886846004) := rfl
  have hInt35 : (5461343034963886846004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5461343034963886846004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-116462052181596711501 : Int) * 5461343034963886846004 = (-116462052181596711501 : Int) * 5461343034963886846004 := rfl
  have hBridge38 : ((q11EdgeS004G023082F01AtanReduced - ((q11EdgeS004G023082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082F01AtanReduced * ((q11EdgeS004G023082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082F01AtanDown_exact : rdn q11EdgeS004G023082F01AtanRatio = q11EdgeS004G023082F01AtanDown := by
  have hBridge1 : q11EdgeS004G023082F01AtanRatio = N3.frac (-116462052181596711501) (5461343034963886846004) := rfl
  have hInt2 : 0 < (5461343034963886846004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-23446866412 : Int) * 5461343034963886846004 ≤ (-116462052181596711501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2584047909306633765872 rfl
  have hInt4 : (-116462052181596711501 : Int) * 1099511627776 < ((-23446866412 : Int)+1) * 5461343034963886846004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2877295125657253080131 rfl
  have hBridge5 : (rdn q11EdgeS004G023082F01AtanRatio) = N3.frac (-23446866412) 1099511627776 := root129_rdn_cert (-23446866412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-23446866412 : Int) * 274877906944 = (-5861716603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082F01AtanRatio) = q11EdgeS004G023082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082F01AtanUp_exact : rup q11EdgeS004G023082F01AtanRatio = q11EdgeS004G023082F01AtanUp := by
  have hBridge1 : q11EdgeS004G023082F01AtanRatio = N3.frac (-116462052181596711501) (5461343034963886846004) := rfl
  have hInt2 : 0 < (5461343034963886846004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-23446866411 : Int)-1) * 5461343034963886846004 < (-116462052181596711501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2584047909306633765871 rfl
  have hInt4 : (-116462052181596711501 : Int) * 1099511627776 ≤ (-23446866411 : Int) * 5461343034963886846004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2877295125657253080132 rfl
  have hBridge5 : (rup q11EdgeS004G023082F01AtanRatio) = N3.frac (-23446866411) 1099511627776 := root129_rup_cert (-23446866411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082F01AtanUp = N3.frac (-23446866411) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-23446866411 : Int) * 1099511627776 = (-23446866411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082F01AtanRatio) = q11EdgeS004G023082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082F01AtanH0 : Rat := ((8531703867753325883446079723353070834077417569525457164869722309703537781442991307718435760398753547201901776822970013 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G023082F01AtanH1 : Rat := ((37634156961320399637276606823020988783587361135483131171660295388474765370261784572100495319003 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G023082F01AtanH2 : Rat := ((298834824105805457949941942176741654948306722414211021692397226404527853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G023082F01AtanH3 : Rat := ((564990257357645873931494300372058121902872542159 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G023082F01AtanH4 : Rat := ((830827263491252584874015 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G023082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082F01AtanP1 : Rat := ((34359721533885859609 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G023082F01AtanP2 : Rat := ((1180590463886179649054929268440857632881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G023082F01AtanP3 : Rat := ((40564759584690263155466376009054830206752378708861628203529 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G023082F01AtanP4 : Rat := ((1393793843418984854143187285320804402496636841068358675865087574685438572360161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G023082F01AtanP5 : Rat := ((47890368335520829903062285578757263759932951055698731655932828301723613631933803454751303430637049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G023082F01AtanP6 : Rat := ((1645499720163720570958849979629903587197773009405010866327561363446845246133357257392860100687785423282180611848053841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G023082F01AtanH6_exact : hsum (-q11EdgeS004G023082F01AtanDown ^ 2) 6 0 = q11EdgeS004G023082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge8 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (-34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082F01AtanH5_exact : hsum (-q11EdgeS004G023082F01AtanDown ^ 2) 5 1 = q11EdgeS004G023082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge8 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (-34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-34359721533885859609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH6)) = q11EdgeS004G023082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F01AtanDown ^ 2) 5 0 q11EdgeS004G023082F01AtanH6 q11EdgeS004G023082F01AtanH5 q11EdgeS004G023082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_001d80c2e4ad3e40 : q11EdgeS004G023082F01AtanH4 = N3.frac (830827263491252584874015) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanH4_exact : hsum (-q11EdgeS004G023082F01AtanDown ^ 2) 4 2 = q11EdgeS004G023082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge8 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (-34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F01AtanH4 = N3.frac (830827263491252584874015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_001d80c2e4ad3e40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-34359721533885859609 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-34359721533885859609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH5) = N3.frac (-34359721533885859609) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-34359721533885859609 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830827263491252584874015 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH5)) = N3.frac (830827263491252584874015) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830827263491252584874015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830827263491252584874015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH5)) = q11EdgeS004G023082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F01AtanDown ^ 2) 4 1 q11EdgeS004G023082F01AtanH5 q11EdgeS004G023082F01AtanH4 q11EdgeS004G023082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1aa335434a13ba03 : q11EdgeS004G023082F01AtanH3 = N3.frac (564990257357645873931494300372058121902872542159) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanH3_exact : hsum (-q11EdgeS004G023082F01AtanDown ^ 2) 3 3 = q11EdgeS004G023082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge8 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (-34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F01AtanH3 = N3.frac (564990257357645873931494300372058121902872542159) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1aa335434a13ba03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F01AtanH4 = N3.frac (830827263491252584874015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_001d80c2e4ad3e40
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-34359721533885859609 : Int) * (830827263491252584874015 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-28546993416319852512420504277421729242160135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH4) = N3.frac (-28546993416319852512420504277421729242160135) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-28546993416319852512420504277421729242160135 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564990257357645873931494300372058121902872542159 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH4)) = N3.frac (564990257357645873931494300372058121902872542159) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564990257357645873931494300372058121902872542159 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564990257357645873931494300372058121902872542159 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH4)) = q11EdgeS004G023082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F01AtanDown ^ 2) 3 2 q11EdgeS004G023082F01AtanH4 q11EdgeS004G023082F01AtanH3 q11EdgeS004G023082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eb389987fa8d7795 : q11EdgeS004G023082F01AtanH2 = N3.frac (298834824105805457949941942176741654948306722414211021692397226404527853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanH2_exact : hsum (-q11EdgeS004G023082F01AtanDown ^ 2) 2 4 = q11EdgeS004G023082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge8 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (-34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F01AtanH2 = N3.frac (298834824105805457949941942176741654948306722414211021692397226404527853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_eb389987fa8d7795
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F01AtanH3 = N3.frac (564990257357645873931494300372058121902872542159) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1aa335434a13ba03
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-34359721533885859609 : Int) * (564990257357645873931494300372058121902872542159 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-19412907912167218665184221626401992196386988583769195615920807755831 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH3) = N3.frac (-19412907912167218665184221626401992196386988583769195615920807755831) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-19412907912167218665184221626401992196386988583769195615920807755831 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298834824105805457949941942176741654948306722414211021692397226404527853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH3)) = N3.frac (298834824105805457949941942176741654948306722414211021692397226404527853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298834824105805457949941942176741654948306722414211021692397226404527853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298834824105805457949941942176741654948306722414211021692397226404527853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH3)) = q11EdgeS004G023082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F01AtanDown ^ 2) 2 3 q11EdgeS004G023082F01AtanH3 q11EdgeS004G023082F01AtanH2 q11EdgeS004G023082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_861f768da1c56e96 : q11EdgeS004G023082F01AtanH1 = N3.frac (37634156961320399637276606823020988783587361135483131171660295388474765370261784572100495319003) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanH1_exact : hsum (-q11EdgeS004G023082F01AtanDown ^ 2) 1 5 = q11EdgeS004G023082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge8 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (-34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F01AtanH1 = N3.frac (37634156961320399637276606823020988783587361135483131171660295388474765370261784572100495319003) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_861f768da1c56e96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F01AtanH2 = N3.frac (298834824105805457949941942176741654948306722414211021692397226404527853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_eb389987fa8d7795
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-34359721533885859609 : Int) * (298834824105805457949941942176741654948306722414211021692397226404527853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-10267881340903236964269498784319632643774779463370740095580115594201049364677758168688189477 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH2) = N3.frac (-10267881340903236964269498784319632643774779463370740095580115594201049364677758168688189477) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-10267881340903236964269498784319632643774779463370740095580115594201049364677758168688189477 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37634156961320399637276606823020988783587361135483131171660295388474765370261784572100495319003 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH2)) = N3.frac (37634156961320399637276606823020988783587361135483131171660295388474765370261784572100495319003) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37634156961320399637276606823020988783587361135483131171660295388474765370261784572100495319003 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37634156961320399637276606823020988783587361135483131171660295388474765370261784572100495319003 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH2)) = q11EdgeS004G023082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F01AtanDown ^ 2) 1 4 q11EdgeS004G023082F01AtanH2 q11EdgeS004G023082F01AtanH1 q11EdgeS004G023082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_858a77cbea2ae897 : q11EdgeS004G023082F01AtanH0 = N3.frac (8531703867753325883446079723353070834077417569525457164869722309703537781442991307718435760398753547201901776822970013) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanH0_exact : hsum (-q11EdgeS004G023082F01AtanDown ^ 2) 0 6 = q11EdgeS004G023082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge8 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (-34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F01AtanH0 = N3.frac (8531703867753325883446079723353070834077417569525457164869722309703537781442991307718435760398753547201901776822970013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_858a77cbea2ae897
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F01AtanH1 = N3.frac (37634156961320399637276606823020988783587361135483131171660295388474765370261784572100495319003) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_861f768da1c56e96
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-34359721533885859609 : Int) * (37634156961320399637276606823020988783587361135483131171660295388474765370261784572100495319003 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-1293099153353520963099898334280530585163466234716129157829980653426339696873365315966275424760996260283597327849827 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH1) = N3.frac (-1293099153353520963099898334280530585163466234716129157829980653426339696873365315966275424760996260283597327849827) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-1293099153353520963099898334280530585163466234716129157829980653426339696873365315966275424760996260283597327849827 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8531703867753325883446079723353070834077417569525457164869722309703537781442991307718435760398753547201901776822970013 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH1)) = N3.frac (8531703867753325883446079723353070834077417569525457164869722309703537781442991307718435760398753547201901776822970013) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8531703867753325883446079723353070834077417569525457164869722309703537781442991307718435760398753547201901776822970013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8531703867753325883446079723353070834077417569525457164869722309703537781442991307718435760398753547201901776822970013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082F01AtanDown ^ 2)) * q11EdgeS004G023082F01AtanH1)) = q11EdgeS004G023082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F01AtanDown ^ 2) 0 5 q11EdgeS004G023082F01AtanH1 q11EdgeS004G023082F01AtanH0 q11EdgeS004G023082F01AtanH1_exact hBridge33
theorem q11EdgeS004G023082F01AtanP0_exact : (q11EdgeS004G023082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G023082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8601883e9e45122d : q11EdgeS004G023082F01AtanP1 = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanP1_exact : (q11EdgeS004G023082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G023082F01AtanP1 = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8601883e9e45122d
  have hBridge2 : q11EdgeS004G023082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge10 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (34359721533885859609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F01AtanP0 * (q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34359721533885859609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (34359721533885859609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F01AtanP0 * (q11EdgeS004G023082F01AtanDown ^ 2)) = q11EdgeS004G023082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01AtanDown ^ 2) 0 q11EdgeS004G023082F01AtanP0 q11EdgeS004G023082F01AtanP1 q11EdgeS004G023082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_57bbb7e734f6d7c9 : q11EdgeS004G023082F01AtanP2 = N3.frac (1180590463886179649054929268440857632881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanP2_exact : (q11EdgeS004G023082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G023082F01AtanP2 = N3.frac (1180590463886179649054929268440857632881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_57bbb7e734f6d7c9
  have hBridge2 : q11EdgeS004G023082F01AtanP1 = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8601883e9e45122d
  have hBridge3 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge10 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34359721533885859609 : Int) * (34359721533885859609 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1180590463886179649054929268440857632881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F01AtanP1 * (q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (1180590463886179649054929268440857632881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1180590463886179649054929268440857632881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1180590463886179649054929268440857632881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F01AtanP1 * (q11EdgeS004G023082F01AtanDown ^ 2)) = q11EdgeS004G023082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01AtanDown ^ 2) 1 q11EdgeS004G023082F01AtanP1 q11EdgeS004G023082F01AtanP2 q11EdgeS004G023082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_34e5cc7ebf37671d : q11EdgeS004G023082F01AtanP3 = N3.frac (40564759584690263155466376009054830206752378708861628203529) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanP3_exact : (q11EdgeS004G023082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G023082F01AtanP3 = N3.frac (40564759584690263155466376009054830206752378708861628203529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_34e5cc7ebf37671d
  have hBridge2 : q11EdgeS004G023082F01AtanP2 = N3.frac (1180590463886179649054929268440857632881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_57bbb7e734f6d7c9
  have hBridge3 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge10 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1180590463886179649054929268440857632881 : Int) * (34359721533885859609 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (40564759584690263155466376009054830206752378708861628203529 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F01AtanP2 * (q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (40564759584690263155466376009054830206752378708861628203529) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40564759584690263155466376009054830206752378708861628203529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (40564759584690263155466376009054830206752378708861628203529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F01AtanP2 * (q11EdgeS004G023082F01AtanDown ^ 2)) = q11EdgeS004G023082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01AtanDown ^ 2) 2 q11EdgeS004G023082F01AtanP2 q11EdgeS004G023082F01AtanP3 q11EdgeS004G023082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3c708301d10dbde4 : q11EdgeS004G023082F01AtanP4 = N3.frac (1393793843418984854143187285320804402496636841068358675865087574685438572360161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanP4_exact : (q11EdgeS004G023082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G023082F01AtanP4 = N3.frac (1393793843418984854143187285320804402496636841068358675865087574685438572360161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3c708301d10dbde4
  have hBridge2 : q11EdgeS004G023082F01AtanP3 = N3.frac (40564759584690263155466376009054830206752378708861628203529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_34e5cc7ebf37671d
  have hBridge3 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge10 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40564759584690263155466376009054830206752378708861628203529 : Int) * (34359721533885859609 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1393793843418984854143187285320804402496636841068358675865087574685438572360161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F01AtanP3 * (q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (1393793843418984854143187285320804402496636841068358675865087574685438572360161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1393793843418984854143187285320804402496636841068358675865087574685438572360161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1393793843418984854143187285320804402496636841068358675865087574685438572360161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F01AtanP3 * (q11EdgeS004G023082F01AtanDown ^ 2)) = q11EdgeS004G023082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01AtanDown ^ 2) 3 q11EdgeS004G023082F01AtanP3 q11EdgeS004G023082F01AtanP4 q11EdgeS004G023082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_31b888d451d2551b : q11EdgeS004G023082F01AtanP5 = N3.frac (47890368335520829903062285578757263759932951055698731655932828301723613631933803454751303430637049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanP5_exact : (q11EdgeS004G023082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G023082F01AtanP5 = N3.frac (47890368335520829903062285578757263759932951055698731655932828301723613631933803454751303430637049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_31b888d451d2551b
  have hBridge2 : q11EdgeS004G023082F01AtanP4 = N3.frac (1393793843418984854143187285320804402496636841068358675865087574685438572360161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3c708301d10dbde4
  have hBridge3 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge10 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1393793843418984854143187285320804402496636841068358675865087574685438572360161 : Int) * (34359721533885859609 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (47890368335520829903062285578757263759932951055698731655932828301723613631933803454751303430637049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F01AtanP4 * (q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (47890368335520829903062285578757263759932951055698731655932828301723613631933803454751303430637049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47890368335520829903062285578757263759932951055698731655932828301723613631933803454751303430637049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (47890368335520829903062285578757263759932951055698731655932828301723613631933803454751303430637049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F01AtanP4 * (q11EdgeS004G023082F01AtanDown ^ 2)) = q11EdgeS004G023082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01AtanDown ^ 2) 4 q11EdgeS004G023082F01AtanP4 q11EdgeS004G023082F01AtanP5 q11EdgeS004G023082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_60e199955e3a1ed3 : q11EdgeS004G023082F01AtanP6 = N3.frac (1645499720163720570958849979629903587197773009405010866327561363446845246133357257392860100687785423282180611848053841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanP6_exact : (q11EdgeS004G023082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G023082F01AtanP6 = N3.frac (1645499720163720570958849979629903587197773009405010866327561363446845246133357257392860100687785423282180611848053841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_60e199955e3a1ed3
  have hBridge2 : q11EdgeS004G023082F01AtanP5 = N3.frac (47890368335520829903062285578757263759932951055698731655932828301723613631933803454751303430637049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_31b888d451d2551b
  have hBridge3 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5861716603 : Int) * (-5861716603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (34359721533885859609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F01AtanDown ^ 2) = (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanDown) := pow_two q11EdgeS004G023082F01AtanDown
  have hBridge10 : (q11EdgeS004G023082F01AtanDown ^ 2) = N3.frac (34359721533885859609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47890368335520829903062285578757263759932951055698731655932828301723613631933803454751303430637049 : Int) * (34359721533885859609 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1645499720163720570958849979629903587197773009405010866327561363446845246133357257392860100687785423282180611848053841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F01AtanP5 * (q11EdgeS004G023082F01AtanDown ^ 2)) = N3.frac (1645499720163720570958849979629903587197773009405010866327561363446845246133357257392860100687785423282180611848053841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1645499720163720570958849979629903587197773009405010866327561363446845246133357257392860100687785423282180611848053841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1645499720163720570958849979629903587197773009405010866327561363446845246133357257392860100687785423282180611848053841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F01AtanP5 * (q11EdgeS004G023082F01AtanDown ^ 2)) = q11EdgeS004G023082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F01AtanDown ^ 2) 5 q11EdgeS004G023082F01AtanP5 q11EdgeS004G023082F01AtanP6 q11EdgeS004G023082F01AtanP5_exact hBridge19
def q11EdgeS004G023082F01AtanSeries : QI := ⟨((-49122856522286939818931863179794927787250664756201649446701497023515232108414003988747909914063732754655332155817084359048170639648655187193306479972547 : Rat) / (45045 * 2 ^ 494)), ((-49122856520191550997367700997670778512155632279455420914472342074934517075488547174872876716560608652384250859190478445062663032541281915358924439170877 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G023082F01AtanShifted : QI := ⟨((49141364763228052263506672161236175427793651461473643004252564523868468930601015158489844569903581499535815334594308430114569684089871292940019240547686659827877152941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((49141364763427884114147157059805325659088835266550356914483354898500925038026375473693187631050164271663775965252195120034988942308761387987106959471859918162535249747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G023082F01AtanPositive : QI := ⟨((295989987459439380186034837197546407443254140080669446387324619777878892003500383981043014544863398376136026248623055314992926527393305024686839838057225720114472683693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((295989987459639212037773909310560744159413261754621419486949516428576532685069890587233270652690733822938355538753559159920333317740037005111470166860098516039926413139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G023082F01AtanValue : QI := ⟨((740597625381 : Rat) / 549755813888), ((370298812691 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5d0a64e3b65055f7 : q11EdgeS004G023082F01AtanSeries.lo = N3.frac (-49122856522286939818931863179794927787250664756201649446701497023515232108414003988747909914063732754655332155817084359048170639648655187193306479972547) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c43b8ca5d852a9d6 : q11EdgeS004G023082F01AtanSeries.hi = N3.frac (-49122856520191550997367700997670778512155632279455420914472342074934517075488547174872876716560608652384250859190478445062663032541281915358924439170877) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanSeries_exact : atser q11EdgeS004G023082F01AtanRatio = q11EdgeS004G023082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082F01AtanRatio q11EdgeS004G023082F01AtanDown q11EdgeS004G023082F01AtanUp q11EdgeS004G023082F01AtanH0 q11EdgeS004G023082F01AtanP6 q11EdgeS004G023082F01AtanSeries
    q11EdgeS004G023082F01AtanDown_exact q11EdgeS004G023082F01AtanUp_exact q11EdgeS004G023082F01AtanH0_exact q11EdgeS004G023082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F01AtanDown = N3.frac (-5861716603) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G023082F01AtanUp = N3.frac (-23446866411) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082F01AtanH0 = N3.frac (8531703867753325883446079723353070834077417569525457164869722309703537781442991307718435760398753547201901776822970013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_858a77cbea2ae897
  have hBridge7 : q11EdgeS004G023082F01AtanP6 = N3.frac (1645499720163720570958849979629903587197773009405010866327561363446845246133357257392860100687785423282180611848053841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_60e199955e3a1ed3
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-5861716603 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5861716602 rfl
  have hBridge11 : q11EdgeS004G023082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-5861716603 : Int) * (8531703867753325883446079723353070834077417569525457164869722309703537781442991307718435760398753547201901776822970013 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-50010430213488986639465528369640342139146656754651279094482159594788735421322167446437836945918303568138531838378403916973225839 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanH0) = N3.frac (-50010430213488986639465528369640342139146656754651279094482159594788735421322167446437836945918303568138531838378403916973225839) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G023082F01AtanDown) = N3.frac (5861716603) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5861716603) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5861716603 : Int) * (1645499720163720570958849979629903587197773009405010866327561363446845246133357257392860100687785423282180611848053841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9645453029915534749042130555382817652366444293854627346547680080617690087231521787790272545857843534954540846514435713027622123 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G023082F01AtanDown) * q11EdgeS004G023082F01AtanP6) = N3.frac (9645453029915534749042130555382817652366444293854627346547680080617690087231521787790272545857843534954540846514435713027622123) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (9645453029915534749042130555382817652366444293854627346547680080617690087231521787790272545857843534954540846514435713027622123 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (9645453029915534749042130555382817652366444293854627346547680080617690087231521787790272545857843534954540846514435713027622123 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G023082F01AtanDown) * q11EdgeS004G023082F01AtanP6) / (13 : Rat)) = N3.frac (9645453029915534749042130555382817652366444293854627346547680080617690087231521787790272545857843534954540846514435713027622123) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-50010430213488986639465528369640342139146656754651279094482159594788735421322167446437836945918303568138531838378403916973225839 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (9645453029915534749042130555382817652366444293854627346547680080617690087231521787790272545857843534954540846514435713027622123 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-49122856522286939818931863179794927787250664756201649446701497023515232108414003988747909914063732754655332155817084359048170639648655187193306479972547 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanH0) - (((-q11EdgeS004G023082F01AtanDown) * q11EdgeS004G023082F01AtanP6) / (13 : Rat))) = N3.frac (-49122856522286939818931863179794927787250664756201649446701497023515232108414003988747909914063732754655332155817084359048170639648655187193306479972547) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-50010430213488986639465528369640342139146656754651279094482159594788735421322167446437836945918303568138531838378403916973225839 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (9645453029915534749042130555382817652366444293854627346547680080617690087231521787790272545857843534954540846514435713027622123 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-49122856522286939818865020190297613131439802791452846520370597564558819540902428565789229321759218308665945567074289503350935671582310147702025058660157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanH0) + (((-q11EdgeS004G023082F01AtanDown) * q11EdgeS004G023082F01AtanP6) / (13 : Rat))) = N3.frac (-49122856522286939818865020190297613131439802791452846520370597564558819540902428565789229321759218308665945567074289503350935671582310147702025058660157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-23446866411 : Int) * 274877906944 - (-5861716603 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G023082F01AtanUp - q11EdgeS004G023082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-49122856522286939818865020190297613131439802791452846520370597564558819540902428565789229321759218308665945567074289503350935671582310147702025058660157 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-49122856520191550997367700997670778512155632279455420914472342074934517075488547174872876716560608652384250859190478445062663032541281915358924439170877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanH0) + (((-q11EdgeS004G023082F01AtanDown) * q11EdgeS004G023082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G023082F01AtanUp - q11EdgeS004G023082F01AtanDown)) = N3.frac (-49122856520191550997367700997670778512155632279455420914472342074934517075488547174872876716560608652384250859190478445062663032541281915358924439170877) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G023082F01AtanSeries.lo = N3.frac (-49122856522286939818931863179794927787250664756201649446701497023515232108414003988747909914063732754655332155817084359048170639648655187193306479972547) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d0a64e3b65055f7
  have hBridge53 : q11EdgeS004G023082F01AtanSeries.hi = N3.frac (-49122856520191550997367700997670778512155632279455420914472342074934517075488547174872876716560608652384250859190478445062663032541281915358924439170877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c43b8ca5d852a9d6
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-49122856522286939818931863179794927787250664756201649446701497023515232108414003988747909914063732754655332155817084359048170639648655187193306479972547 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-49122856522286939818931863179794927787250664756201649446701497023515232108414003988747909914063732754655332155817084359048170639648655187193306479972547 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanH0) - (((-q11EdgeS004G023082F01AtanDown) * q11EdgeS004G023082F01AtanP6) / (13 : Rat))) = q11EdgeS004G023082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-49122856520191550997367700997670778512155632279455420914472342074934517075488547174872876716560608652384250859190478445062663032541281915358924439170877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-49122856520191550997367700997670778512155632279455420914472342074934517075488547174872876716560608652384250859190478445062663032541281915358924439170877 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G023082F01AtanDown * q11EdgeS004G023082F01AtanH0) + (((-q11EdgeS004G023082F01AtanDown) * q11EdgeS004G023082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G023082F01AtanUp - q11EdgeS004G023082F01AtanDown)) = q11EdgeS004G023082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_26ffc123eac3bd16 : q11EdgeS004G023082F01AtanShifted.lo = N3.frac (49141364763228052263506672161236175427793651461473643004252564523868468930601015158489844569903581499535815334594308430114569684089871292940019240547686659827877152941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_351fd008a79992a3 : q11EdgeS004G023082F01AtanShifted.hi = N3.frac (49141364763427884114147157059805325659088835266550356914483354898500925038026375473693187631050164271663775965252195120034988942308761387987106959471859918162535249747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanShifted_exact : atanS q11EdgeS004G023082F01AtanReduced = q11EdgeS004G023082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082F01AtanReduced q11EdgeS004G023082F01AtanRatio q11EdgeS004G023082F01AtanIndex q11EdgeS004G023082F01AtanSeries q11EdgeS004G023082F01AtanShifted
    q11EdgeS004G023082F01AtanIndex_exact q11EdgeS004G023082F01AtanRatio_exact q11EdgeS004G023082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082F01AtanSeries.lo = N3.frac (-49122856522286939818931863179794927787250664756201649446701497023515232108414003988747909914063732754655332155817084359048170639648655187193306479972547) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d0a64e3b65055f7
  have hBridge9 : q11EdgeS004G023082F01AtanSeries.hi = N3.frac (-49122856520191550997367700997670778512155632279455420914472342074934517075488547174872876716560608652384250859190478445062663032541281915358924439170877) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c43b8ca5d852a9d6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-49122856522286939818931863179794927787250664756201649446701497023515232108414003988747909914063732754655332155817084359048170639648655187193306479972547 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (49141364763228052263506672161236175427793651461473643004252564523868468930601015158489844569903581499535815334594308430114569684089871292940019240547686659827877152941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G023082F01AtanSeries.lo) = N3.frac (49141364763228052263506672161236175427793651461473643004252564523868468930601015158489844569903581499535815334594308430114569684089871292940019240547686659827877152941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-49122856520191550997367700997670778512155632279455420914472342074934517075488547174872876716560608652384250859190478445062663032541281915358924439170877 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (49141364763427884114147157059805325659088835266550356914483354898500925038026375473693187631050164271663775965252195120034988942308761387987106959471859918162535249747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G023082F01AtanSeries.hi) = N3.frac (49141364763427884114147157059805325659088835266550356914483354898500925038026375473693187631050164271663775965252195120034988942308761387987106959471859918162535249747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082F01AtanShifted.lo = N3.frac (49141364763228052263506672161236175427793651461473643004252564523868468930601015158489844569903581499535815334594308430114569684089871292940019240547686659827877152941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26ffc123eac3bd16
  have hBridge21 : q11EdgeS004G023082F01AtanShifted.hi = N3.frac (49141364763427884114147157059805325659088835266550356914483354898500925038026375473693187631050164271663775965252195120034988942308761387987106959471859918162535249747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_351fd008a79992a3
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (49141364763228052263506672161236175427793651461473643004252564523868468930601015158489844569903581499535815334594308430114569684089871292940019240547686659827877152941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (49141364763228052263506672161236175427793651461473643004252564523868468930601015158489844569903581499535815334594308430114569684089871292940019240547686659827877152941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G023082F01AtanSeries.lo) = q11EdgeS004G023082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (49141364763427884114147157059805325659088835266550356914483354898500925038026375473693187631050164271663775965252195120034988942308761387987106959471859918162535249747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (49141364763427884114147157059805325659088835266550356914483354898500925038026375473693187631050164271663775965252195120034988942308761387987106959471859918162535249747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G023082F01AtanSeries.hi) = q11EdgeS004G023082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dd91cfd7bf7347cf : q11EdgeS004G023082F01AtanPositive.lo = N3.frac (295989987459439380186034837197546407443254140080669446387324619777878892003500383981043014544863398376136026248623055314992926527393305024686839838057225720114472683693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a96120b6fa43db71 : q11EdgeS004G023082F01AtanPositive.hi = N3.frac (295989987459639212037773909310560744159413261754621419486949516428576532685069890587233270652690733822938355538753559159920333317740037005111470166860098516039926413139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F01AtanPositive_exact : atanP q11EdgeS004G023082F01AtanMagnitude = q11EdgeS004G023082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082F01AtanMagnitude q11EdgeS004G023082F01AtanReduced q11EdgeS004G023082F01AtanShifted q11EdgeS004G023082F01AtanPositive
    q11EdgeS004G023082F01AtanReduced_exact q11EdgeS004G023082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F01AtanMagnitude = N3.frac (1291872599531596711501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (1 : Int) * 293852636837500000000 < (1291872599531596711501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998019962694096711500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082F01AtanShifted.lo = N3.frac (49141364763228052263506672161236175427793651461473643004252564523868468930601015158489844569903581499535815334594308430114569684089871292940019240547686659827877152941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26ffc123eac3bd16
  have hBridge24 : q11EdgeS004G023082F01AtanShifted.hi = N3.frac (49141364763427884114147157059805325659088835266550356914483354898500925038026375473693187631050164271663775965252195120034988942308761387987106959471859918162535249747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_351fd008a79992a3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (49141364763427884114147157059805325659088835266550356914483354898500925038026375473693187631050164271663775965252195120034988942308761387987106959471859918162535249747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (295989987459439380186034837197546407443254140080669446387324619777878892003500383981043014544863398376136026248623055314992926527393305024686839838057225720114472683693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082F01AtanShifted.hi) = N3.frac (295989987459439380186034837197546407443254140080669446387324619777878892003500383981043014544863398376136026248623055314992926527393305024686839838057225720114472683693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (49141364763228052263506672161236175427793651461473643004252564523868468930601015158489844569903581499535815334594308430114569684089871292940019240547686659827877152941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (295989987459639212037773909310560744159413261754621419486949516428576532685069890587233270652690733822938355538753559159920333317740037005111470166860098516039926413139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082F01AtanShifted.lo) = N3.frac (295989987459639212037773909310560744159413261754621419486949516428576532685069890587233270652690733822938355538753559159920333317740037005111470166860098516039926413139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082F01AtanPositive.lo = N3.frac (295989987459439380186034837197546407443254140080669446387324619777878892003500383981043014544863398376136026248623055314992926527393305024686839838057225720114472683693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd91cfd7bf7347cf
  have hBridge46 : q11EdgeS004G023082F01AtanPositive.hi = N3.frac (295989987459639212037773909310560744159413261754621419486949516428576532685069890587233270652690733822938355538753559159920333317740037005111470166860098516039926413139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a96120b6fa43db71
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (295989987459439380186034837197546407443254140080669446387324619777878892003500383981043014544863398376136026248623055314992926527393305024686839838057225720114472683693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (295989987459439380186034837197546407443254140080669446387324619777878892003500383981043014544863398376136026248623055314992926527393305024686839838057225720114472683693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082F01AtanShifted.hi) = q11EdgeS004G023082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (295989987459639212037773909310560744159413261754621419486949516428576532685069890587233270652690733822938355538753559159920333317740037005111470166860098516039926413139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (295989987459639212037773909310560744159413261754621419486949516428576532685069890587233270652690733822938355538753559159920333317740037005111470166860098516039926413139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082F01AtanShifted.lo) = q11EdgeS004G023082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082F01AtanValue_exact : atanI q11EdgeS004G023082F01AtanArgument = q11EdgeS004G023082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082F01AtanArgument q11EdgeS004G023082F01AtanMagnitude q11EdgeS004G023082F01AtanPositive q11EdgeS004G023082F01AtanValue
    q11EdgeS004G023082F01AtanMagnitude_exact q11EdgeS004G023082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F01AtanArgument = N3.frac (1291872599531596711501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (0 : Int) * 293852636837500000000 ≤ (1291872599531596711501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1291872599531596711501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082F01AtanPositive.lo = N3.frac (295989987459439380186034837197546407443254140080669446387324619777878892003500383981043014544863398376136026248623055314992926527393305024686839838057225720114472683693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd91cfd7bf7347cf
  have hBridge10 : q11EdgeS004G023082F01AtanPositive.hi = N3.frac (295989987459639212037773909310560744159413261754621419486949516428576532685069890587233270652690733822938355538753559159920333317740037005111470166860098516039926413139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a96120b6fa43db71
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1481195250762 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (295989987459439380186034837197546407443254140080669446387324619777878892003500383981043014544863398376136026248623055314992926527393305024686839838057225720114472683693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 113006854364931722221922534763662626298174157665465863141325975642643136196901396181408211508893031358539857295143647536123865007510648727858070625717645503177601056768 rfl
  have hInt13 : (295989987459439380186034837197546407443254140080669446387324619777878892003500383981043014544863398376136026248623055314992926527393305024686839838057225720114472683693 : Int) * 1099511627776 < ((1481195250762 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 106710588524105574750865039011389211580647097547571051687503282554739473139249138753465520385630399642857649130424729539384656968229258790301055902282354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G023082F01AtanPositive.lo) = N3.frac (1481195250762) 1099511627776 := root129_rdn_cert (1481195250762 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1481195250764 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (295989987459639212037773909310560744159413261754621419486949516428576532685069890587233270652690733822938355538753559159920333317740037005111470166860098516039926413139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113006856063013900649376157797689142776728784067963279736830109240506817918184752314094251476782932256895204876734991069266186270452201714803709370781535917718963748863 rfl
  have hInt17 : (295989987459639212037773909310560744159413261754621419486949516428576532685069890587233270652690733822938355538753559159920333317740037005111470166860098516039926413139 : Int) * 1099511627776 ≤ (1481195250764 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106710586826023396323411415977362695102092471145073635091999148956875791417965782620779480417740498744502301548833386006242335705287705803355417157218464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G023082F01AtanPositive.hi) = N3.frac (1481195250764) 1099511627776 := root129_rup_cert (1481195250764 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082F01AtanValue.lo = N3.frac (740597625381) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G023082F01AtanValue.hi = N3.frac (370298812691) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1481195250762 : Int) * 549755813888 = (740597625381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082F01AtanPositive.lo) = q11EdgeS004G023082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1481195250764 : Int) * 274877906944 = (370298812691 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082F01AtanPositive.hi) = q11EdgeS004G023082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082F01 : EV := ⟨⟨((144660405665 : Rat) / 68719476736), ((289320811331 : Rat) / 137438953472)⟩, ⟨((354221298605 : Rat) / 274877906944), ((2833770388843 : Rat) / 2199023255552)⟩, ⟨((740597625381 : Rat) / 549755813888), ((370298812691 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G023082F01AtU_exact : edge q11EdgeS004G023082F01U q11EdgeS004G023082Y = q11EdgeS004G023082F01 := by
  refine q11Edge082_exact q11EdgeS004G023082F01U q11EdgeS004G023082Y q11EdgeS004G023082F01LogArgument q11EdgeS004G023082F01AtanArgument q11EdgeS004G023082F01LogValue q11EdgeS004G023082F01AtanValue q11EdgeS004G023082F01
    q11EdgeS004G023082F01LogArgument_exact q11EdgeS004G023082F01AtanArgument_exact q11EdgeS004G023082F01LogValue_exact q11EdgeS004G023082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F01U = N3.frac (1291872599531596711501) (365191213166096245000) := rfl
  have hBridge5 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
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
  have hInt17 : 0 < (365191213166096245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365191213166096244999 rfl
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (1291872599531596711501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1291872599531596711501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082F01LogValue.lo = N3.frac (354221298605) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G023082F01LogValue.hi = N3.frac (2833770388843) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (354221298605 : Int) * (274877906944 : Int) = (354221298605 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.lo) = N3.frac (354221298605) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2833770388843 : Int) * (2199023255552 : Int) = (2833770388843 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.hi) = N3.frac (2833770388843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082F01AtanValue.lo = N3.frac (740597625381) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G023082F01AtanValue.hi = N3.frac (370298812691) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((354221298605 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (79343391661 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.lo) - (1 : Rat)) = N3.frac (79343391661) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (100382996309436671248857825280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1291872599531596711501 : Int) * (79343391661 : Int) * (100382996309436671248857825280000 : Int) = (102501553640749683025323466193161 : Int) * 365191213166096245000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.lo) - (1 : Rat))) = N3.frac (102501553640749683025323466193161) (100382996309436671248857825280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (740597625381 : Int) * (1254787453867958390610722816 : Int) = (1360166031586236659828671875 : Int) * 73038242633219249 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082F01AtanValue.lo) = N3.frac (1360166031586236659828671875) (1254787453867958390610722816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (100382996309436671248857825280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (100382996309436671248857825280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((102501553640749683025323466193161 : Int) * 1254787453867958390610722816 + (1360166031586236659828671875 : Int) * 100382996309436671248857825280000) * (100382996309436671248857825280000 : Int) = (211314836167648615811617216193161 : Int) * 100382996309436671248857825280000 * 1254787453867958390610722816 := rfl
  have hBridge57 : ((q11EdgeS004G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F01AtanValue.lo)) = N3.frac (211314836167648615811617216193161) (100382996309436671248857825280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2833770388843 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (634747133291 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.hi) - (1 : Rat)) = N3.frac (634747133291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1291872599531596711501 : Int) * (634747133291 : Int) * (803063970475493369990862602240000 : Int) = (820012429129873082001182519679791 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.hi) - (1 : Rat))) = N3.frac (820012429129873082001182519679791) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (370298812691 : Int) * (627393726933979195305361408 : Int) = (680083015794036619404453125 : Int) * 73038242633219249 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082F01AtanValue.hi) = N3.frac (680083015794036619404453125) (627393726933979195305361408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((820012429129873082001182519679791 : Int) * 627393726933979195305361408 + (680083015794036619404453125 : Int) * 803063970475493369990862602240000) * (803063970475493369990862602240000 : Int) = (1690518689346239954838882519679791 : Int) * 803063970475493369990862602240000 * 627393726933979195305361408 := rfl
  have hBridge77 : ((q11EdgeS004G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F01AtanValue.hi)) = N3.frac (1690518689346239954838882519679791) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (100382996309436671248857825280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2314566490640 : Int) * 100382996309436671248857825280000 ≤ (211314836167648615811617216193161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49179513632253980936281769639936 rfl
  have hInt80 : (211314836167648615811617216193161 : Int) * 1099511627776 < ((2314566490640 : Int)+1) * 100382996309436671248857825280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51203482677182690312576055640063 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F01AtanValue.lo))) = N3.frac (2314566490640) 1099511627776 := root129_rdn_cert (2314566490640 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (803063970475493369990862602240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2314566490648 : Int)-1) * 803063970475493369990862602240000 < (1690518689346239954838882519679791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325652714322051306968315452194815 rfl
  have hInt84 : (1690518689346239954838882519679791 : Int) * 1099511627776 ≤ (2314566490648 : Int) * 803063970475493369990862602240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 477411256153442063022547150045184 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F01AtanValue.hi))) = N3.frac (2314566490648) 1099511627776 := root129_rup_cert (2314566490648 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082F01.g.lo = N3.frac (144660405665) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2314566490640 : Int) * 68719476736 = (144660405665 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F01AtanValue.lo))) = q11EdgeS004G023082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082F01.g.hi = N3.frac (289320811331) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2314566490648 : Int) * 137438953472 = (289320811331 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F01AtanValue.hi))) = q11EdgeS004G023082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082F01.l.lo = N3.frac (354221298605) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (354221298605 : Int) * 274877906944 = (354221298605 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.lo) = q11EdgeS004G023082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082F01.l.hi = N3.frac (2833770388843) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2833770388843 : Int) * 2199023255552 = (2833770388843 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F01LogValue.hi) = q11EdgeS004G023082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082F01.a.lo = N3.frac (740597625381) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (740597625381 : Int) * 549755813888 = (740597625381 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G023082F01AtanValue.lo = q11EdgeS004G023082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082F01.a.hi = N3.frac (370298812691) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (370298812691 : Int) * 274877906944 = (370298812691 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G023082F01AtanValue.hi = q11EdgeS004G023082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082F01_exact : edge (q11EdgeS004G023082X + frequencyEdge 1) q11EdgeS004G023082Y = q11EdgeS004G023082F01 := by
  rw [q11EdgeS004G023082F01U_exact]
  exact q11EdgeS004G023082F01AtU_exact

end Li2Lean.P0.Q11Data
end
