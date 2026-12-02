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
def q11EdgeS004G023082F03U : Rat := ((2022255025863789201501 : Rat) / 365191213166096245000)
def q11EdgeS004G023082F03LogArgument : Rat := ((4175864761807706394299807619679735180653001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082F03AtanArgument : Rat := ((2022255025863789201501 : Rat) / 293852636837500000000)
theorem q11EdgeS004G023082F03U_exact : q11EdgeS004G023082X + frequencyEdge 3 = q11EdgeS004G023082F03U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 2 + (7 : Int) * 365191213166096245000) * (365191213166096245000 : Int) = (2022255025863789201501 : Int) * 365191213166096245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G023082X + frequencyEdge 3) = N3.frac (2022255025863789201501) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082F03U = N3.frac (2022255025863789201501) (365191213166096245000) := rfl
  have hInt9 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2022255025863789201501 : Int) * 365191213166096245000 = (2022255025863789201501 : Int) * 365191213166096245000 := rfl
  have hBridge12 : (q11EdgeS004G023082X + frequencyEdge 3) = q11EdgeS004G023082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082F03LogArgument_exact : q11EdgeS004G023082F03U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082F03LogArgument := by
  have hBridge1 : q11EdgeS004G023082F03U = N3.frac (2022255025863789201501) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2022255025863789201501 : Int) * (2022255025863789201501 : Int) * (133364622173725147400178332603100025000000 : Int) = (4089515389631354732298401369679735180653001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082F03U * q11EdgeS004G023082F03U) = N3.frac (4089515389631354732298401369679735180653001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03U ^ 2) = (q11EdgeS004G023082F03U * q11EdgeS004G023082F03U) := pow_two q11EdgeS004G023082F03U
  have hBridge8 : (q11EdgeS004G023082F03U ^ 2) = N3.frac (4089515389631354732298401369679735180653001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4089515389631354732298401369679735180653001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (4175864761807706394299807619679735180653001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082F03U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (4175864761807706394299807619679735180653001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082F03LogArgument = N3.frac (4175864761807706394299807619679735180653001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4175864761807706394299807619679735180653001 : Int) * 133364622173725147400178332603100025000000 = (4175864761807706394299807619679735180653001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082F03U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082F03AtanArgument_exact : q11EdgeS004G023082F03U / q11EdgeS004G023082Y = q11EdgeS004G023082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G023082F03U = N3.frac (2022255025863789201501) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2022255025863789201501 : Int) * 73038242633219249 * (293852636837500000000 : Int) = (2022255025863789201501 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082F03U / q11EdgeS004G023082Y) = N3.frac (2022255025863789201501) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082F03AtanArgument = N3.frac (2022255025863789201501) (293852636837500000000) := rfl
  have hInt10 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2022255025863789201501 : Int) * 293852636837500000000 = (2022255025863789201501 : Int) * 293852636837500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082F03U / q11EdgeS004G023082Y) = q11EdgeS004G023082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082F03LogK : Int := 5
def q11EdgeS004G023082F03LogDown : Rat := ((1075859687053 : Rat) / 1099511627776)
def q11EdgeS004G023082F03LogUp : Rat := ((537929843527 : Rat) / 549755813888)
def q11EdgeS004G023082F03LogY : Rat := ((-23651940723 : Rat) / 2175371314829)
theorem q11EdgeS004G023082F03LogK_exact : logRed q11EdgeS004G023082F03LogArgument = q11EdgeS004G023082F03LogK := by
  have hBridge1 : q11EdgeS004G023082F03LogArgument = N3.frac (4175864761807706394299807619679735180653001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (54589710129993663584211813712790153347001 : Int) * 4175864761807706394299807619679735180653001 + (-1709293238143699811955569133069765504616837 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082F03LogArgument.num = (4175864761807706394299807619679735180653001 : Int) ∧ q11EdgeS004G023082F03LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (54589710129993663584211813712790153347001) (-1709293238143699811955569133069765504616837) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4175864761807706394299807619679735180653001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4175864761807706394299807619679735180653001 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4175864761807706394299807619679735180653001 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 133364622173725147400178332603100025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (133364622173725147400178332603100025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 133364622173725147400178332603100025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4267667909559204716805706643299200800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4175864761807706394299807619679735180653001 : Int) * 1 * (4267667909559204716805706643299200800000000 : Int) = (4175864761807706394299807619679735180653001 : Int) * 133364622173725147400178332603100025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082F03LogArgument / pow2z (5 : Int)) = N3.frac (4175864761807706394299807619679735180653001) (4267667909559204716805706643299200800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4267667909559204716805706643299200800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4267667909559204716805706643299200799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4175864761807706394299807619679735180653001 : Int) * 3 ≤ (4 : Int) * 4267667909559204716805706643299200800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4543077352813699684323403714157597658040997 rfl
  have hBridge42 : (q11EdgeS004G023082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4267667909559204716805706643299200800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4267667909559204716805706643299200799999999 rfl
  have hInt45 : (2 : Int) * 4267667909559204716805706643299200800000000 ≤ (4175864761807706394299807619679735180653001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3992258466304709749288009572440803941959003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G023082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4175864761807706394299807619679735180653001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G023082F03LogDown_exact : rdn (q11EdgeS004G023082F03LogArgument / pow2z q11EdgeS004G023082F03LogK) = q11EdgeS004G023082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G023082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F03LogArgument = N3.frac (4175864761807706394299807619679735180653001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4267667909559204716805706643299200800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4175864761807706394299807619679735180653001 : Int) * 1 * (4267667909559204716805706643299200800000000 : Int) = (4175864761807706394299807619679735180653001 : Int) * 133364622173725147400178332603100025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F03LogArgument / pow2z q11EdgeS004G023082F03LogK) = N3.frac (4175864761807706394299807619679735180653001) (4267667909559204716805706643299200800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4267667909559204716805706643299200800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1075859687053 : Int) * 4267667909559204716805706643299200800000000 ≤ (4175864761807706394299807619679735180653001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3133080099516124613312288147387309729355776 rfl
  have hInt18 : (4175864761807706394299807619679735180653001 : Int) * 1099511627776 < ((1075859687053 : Int)+1) * 4267667909559204716805706643299200800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134587810043080103493418495911891070644223 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082F03LogArgument / pow2z q11EdgeS004G023082F03LogK)) = N3.frac (1075859687053) 1099511627776 := root129_rdn_cert (1075859687053 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082F03LogDown = N3.frac (1075859687053) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1075859687053 : Int) * 1099511627776 = (1075859687053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082F03LogArgument / pow2z q11EdgeS004G023082F03LogK)) = q11EdgeS004G023082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082F03LogUp_exact : rup (q11EdgeS004G023082F03LogArgument / pow2z q11EdgeS004G023082F03LogK) = q11EdgeS004G023082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G023082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F03LogArgument = N3.frac (4175864761807706394299807619679735180653001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4267667909559204716805706643299200800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4175864761807706394299807619679735180653001 : Int) * 1 * (4267667909559204716805706643299200800000000 : Int) = (4175864761807706394299807619679735180653001 : Int) * 133364622173725147400178332603100025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F03LogArgument / pow2z q11EdgeS004G023082F03LogK) = N3.frac (4175864761807706394299807619679735180653001) (4267667909559204716805706643299200800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4267667909559204716805706643299200800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1075859687054 : Int)-1) * 4267667909559204716805706643299200800000000 < (4175864761807706394299807619679735180653001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3133080099516124613312288147387309729355775 rfl
  have hInt18 : (4175864761807706394299807619679735180653001 : Int) * 1099511627776 ≤ (1075859687054 : Int) * 4267667909559204716805706643299200800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1134587810043080103493418495911891070644224 rfl
  have hBridge19 : (rup (q11EdgeS004G023082F03LogArgument / pow2z q11EdgeS004G023082F03LogK)) = N3.frac (1075859687054) 1099511627776 := root129_rup_cert (1075859687054 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082F03LogUp = N3.frac (537929843527) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1075859687054 : Int) * 549755813888 = (537929843527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082F03LogArgument / pow2z q11EdgeS004G023082F03LogK)) = q11EdgeS004G023082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082F03LogY_exact : logCoordinate q11EdgeS004G023082F03LogDown = q11EdgeS004G023082F03LogY := by
  have hBridge1 : q11EdgeS004G023082F03LogDown = N3.frac (1075859687053) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1075859687053 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-23651940723 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082F03LogDown - (1 : Rat)) = N3.frac (-23651940723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1075859687053 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2175371314829 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082F03LogDown + (1 : Rat)) = N3.frac (2175371314829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-23651940723 : Int) * 1099511627776 * (2175371314829 : Int) = (-23651940723 : Int) * 1099511627776 * (2175371314829 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082F03LogDown - (1 : Rat)) / (q11EdgeS004G023082F03LogDown + (1 : Rat))) = N3.frac (-23651940723) (2175371314829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082F03LogDown = ((q11EdgeS004G023082F03LogDown - (1 : Rat)) / (q11EdgeS004G023082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082F03LogDown = N3.frac (-23651940723) (2175371314829) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt23 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-23651940723 : Int) * 2175371314829 = (-23651940723 : Int) * 2175371314829 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082F03LogDown = q11EdgeS004G023082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082F03LogH0 : Rat := ((913717238123076083689654965934770096924464317304419678055243532317021404092116141065106706476223989232990980195754630978517612 : Rat) / 913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385)
def q11EdgeS004G023082F03LogH1 : Rat := ((193089525158621584208018133577863888846478388048694876063329694560476279968408206790000699419578308289 : Rat) / 579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955)
def q11EdgeS004G023082F03LogH2 : Rat := ((8160706954573520478952736725475871416208841032885452782885587037192705239392 : Rat) / 40800089371829462044315023639247048587118860127239014238603155763039151990585)
def q11EdgeS004G023082F03LogH3 : Rat := ((246357737967026530245904360037433660914551263821095 : Rat) / 1724345607601852318546424876412228687294554768558237)
def q11EdgeS004G023082F03LogH4 : Rat := ((52059678659889053340156212 : Rat) / 468491795380704371294624859)
def q11EdgeS004G023082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082F03LogP1 : Rat := ((559414299964305762729 : Rat) / 4732240357380852235299241)
def q11EdgeS004G023082F03LogP2 : Rat := ((312944359004554266487293327974358445527441 : Rat) / 22394098800024056085018504888470502432396815176081)
def q11EdgeS004G023082F03LogP3 : Rat := ((175065549520311111596073090605853335998529565647640792204546489 : Rat) / 105974258108647953361857204257784541784724312018802634385982222761140654521)
def q11EdgeS004G023082F03LogP4 : Rat := ((97934171832771345013183125679062027452338607879520620399216369743065210456684008481 : Rat) / 501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561)
def q11EdgeS004G023082F03LogP5 : Rat := ((54785776178413813464270503701174147632868932685286422282707906822091252717902329996726249033407809704649 : Rat) / 2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201)
def q11EdgeS004G023082F03LogP6 : Rat := ((30647946628848502075457256552422139136101637262987817539072305071791725208812944644561187498342619094227134315397842162227121 : Rat) / 11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441)
theorem q11EdgeS004G023082F03LogH6_exact : hsum (q11EdgeS004G023082F03LogY ^ 2) 6 0 = q11EdgeS004G023082F03LogH6 := by
  have hBridge1 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt2 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge6 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge8 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082F03LogH5_exact : hsum (q11EdgeS004G023082F03LogY ^ 2) 5 1 = q11EdgeS004G023082F03LogH5 := by
  have hBridge1 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt2 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge6 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge8 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559414299964305762729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4732240357380852235299241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH6)) = q11EdgeS004G023082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 5 0 q11EdgeS004G023082F03LogH6 q11EdgeS004G023082F03LogH5 q11EdgeS004G023082F03LogH6_exact hBridge32
theorem q11EdgeS004G023082F03LogH4_exact : hsum (q11EdgeS004G023082F03LogY ^ 2) 4 2 = q11EdgeS004G023082F03LogH4 := by
  have hBridge1 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt2 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge6 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge8 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F03LogH4 = N3.frac (52059678659889053340156212) (468491795380704371294624859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52054643931189374588291651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559414299964305762729 : Int) * (1 : Int) * (52054643931189374588291651 : Int) = (559414299964305762729 : Int) * 4732240357380852235299241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH5) = N3.frac (559414299964305762729) (52054643931189374588291651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52054643931189374588291651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (468491795380704371294624859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52054643931189374588291651 + (559414299964305762729 : Int) * 9) * (468491795380704371294624859 : Int) = (52059678659889053340156212 : Int) * 9 * 52054643931189374588291651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH5)) = N3.frac (52059678659889053340156212) (468491795380704371294624859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (468491795380704371294624859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (468491795380704371294624859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52059678659889053340156212 : Int) * 468491795380704371294624859 = (52059678659889053340156212 : Int) * 468491795380704371294624859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH5)) = q11EdgeS004G023082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 4 1 q11EdgeS004G023082F03LogH5 q11EdgeS004G023082F03LogH4 q11EdgeS004G023082F03LogH5_exact hBridge32
theorem q11EdgeS004G023082F03LogH3_exact : hsum (q11EdgeS004G023082F03LogY ^ 2) 3 3 = q11EdgeS004G023082F03LogH3 := by
  have hBridge1 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt2 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge6 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge8 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F03LogH3 = N3.frac (246357737967026530245904360037433660914551263821095) (1724345607601852318546424876412228687294554768558237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F03LogH4 = N3.frac (52059678659889053340156212) (468491795380704371294624859) := rfl
  have hInt19 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (468491795380704371294624859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (246335086800264616935203553773175526756364966936891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559414299964305762729 : Int) * (52059678659889053340156212 : Int) * (246335086800264616935203553773175526756364966936891 : Int) = (3235880965987615814400894894019165455185269172 : Int) * 4732240357380852235299241 * 468491795380704371294624859 := rfl
  have hBridge23 : ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH4) = N3.frac (3235880965987615814400894894019165455185269172) (246335086800264616935203553773175526756364966936891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (246335086800264616935203553773175526756364966936891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1724345607601852318546424876412228687294554768558237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 246335086800264616935203553773175526756364966936891 + (3235880965987615814400894894019165455185269172 : Int) * 7) * (1724345607601852318546424876412228687294554768558237 : Int) = (246357737967026530245904360037433660914551263821095 : Int) * 7 * 246335086800264616935203553773175526756364966936891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH4)) = N3.frac (246357737967026530245904360037433660914551263821095) (1724345607601852318546424876412228687294554768558237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1724345607601852318546424876412228687294554768558237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1724345607601852318546424876412228687294554768558237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (246357737967026530245904360037433660914551263821095 : Int) * 1724345607601852318546424876412228687294554768558237 = (246357737967026530245904360037433660914551263821095 : Int) * 1724345607601852318546424876412228687294554768558237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH4)) = q11EdgeS004G023082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 3 2 q11EdgeS004G023082F03LogH4 q11EdgeS004G023082F03LogH3 q11EdgeS004G023082F03LogH4_exact hBridge32
theorem q11EdgeS004G023082F03LogH2_exact : hsum (q11EdgeS004G023082F03LogY ^ 2) 2 4 = q11EdgeS004G023082F03LogH2 := by
  have hBridge1 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt2 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge6 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge8 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F03LogH2 = N3.frac (8160706954573520478952736725475871416208841032885452782885587037192705239392) (40800089371829462044315023639247048587118860127239014238603155763039151990585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F03LogH3 = N3.frac (246357737967026530245904360037433660914551263821095) (1724345607601852318546424876412228687294554768558237) := rfl
  have hInt19 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1724345607601852318546424876412228687294554768558237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8160017874365892408863004727849409717423772025447802847720631152607830398117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559414299964305762729 : Int) * (246357737967026530245904360037433660914551263821095 : Int) * (8160017874365892408863004727849409717423772025447802847720631152607830398117 : Int) = (137816041525614017946399525292339757013801487529987032991176916974968255 : Int) * 4732240357380852235299241 * 1724345607601852318546424876412228687294554768558237 := rfl
  have hBridge23 : ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH3) = N3.frac (137816041525614017946399525292339757013801487529987032991176916974968255) (8160017874365892408863004727849409717423772025447802847720631152607830398117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8160017874365892408863004727849409717423772025447802847720631152607830398117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40800089371829462044315023639247048587118860127239014238603155763039151990585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8160017874365892408863004727849409717423772025447802847720631152607830398117 + (137816041525614017946399525292339757013801487529987032991176916974968255 : Int) * 5) * (40800089371829462044315023639247048587118860127239014238603155763039151990585 : Int) = (8160706954573520478952736725475871416208841032885452782885587037192705239392 : Int) * 5 * 8160017874365892408863004727849409717423772025447802847720631152607830398117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH3)) = N3.frac (8160706954573520478952736725475871416208841032885452782885587037192705239392) (40800089371829462044315023639247048587118860127239014238603155763039151990585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40800089371829462044315023639247048587118860127239014238603155763039151990585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40800089371829462044315023639247048587118860127239014238603155763039151990585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8160706954573520478952736725475871416208841032885452782885587037192705239392 : Int) * 40800089371829462044315023639247048587118860127239014238603155763039151990585 = (8160706954573520478952736725475871416208841032885452782885587037192705239392 : Int) * 40800089371829462044315023639247048587118860127239014238603155763039151990585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH3)) = q11EdgeS004G023082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 2 3 q11EdgeS004G023082F03LogH3 q11EdgeS004G023082F03LogH2 q11EdgeS004G023082F03LogH3_exact hBridge32
theorem q11EdgeS004G023082F03LogH1_exact : hsum (q11EdgeS004G023082F03LogY ^ 2) 1 5 = q11EdgeS004G023082F03LogH1 := by
  have hBridge1 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt2 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge6 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge8 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F03LogH1 = N3.frac (193089525158621584208018133577863888846478388048694876063329694560476279968408206790000699419578308289) (579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F03LogH2 = N3.frac (8160706954573520478952736725475871416208841032885452782885587037192705239392) (40800089371829462044315023639247048587118860127239014238603155763039151990585) := rfl
  have hInt19 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40800089371829462044315023639247048587118860127239014238603155763039151990585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193075829510116964445377333489194558265791644410348354321184878784714969031083659400651595088289645985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559414299964305762729 : Int) * (8160706954573520478952736725475871416208841032885452782885587037192705239392 : Int) * (193075829510116964445377333489194558265791644410348354321184878784714969031083659400651595088289645985 : Int) = (4565216168206587546933362889776860228914546115507247381605258587103645774849129783034777096220768 : Int) * 4732240357380852235299241 * 40800089371829462044315023639247048587118860127239014238603155763039151990585 := rfl
  have hBridge23 : ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH2) = N3.frac (4565216168206587546933362889776860228914546115507247381605258587103645774849129783034777096220768) (193075829510116964445377333489194558265791644410348354321184878784714969031083659400651595088289645985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193075829510116964445377333489194558265791644410348354321184878784714969031083659400651595088289645985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 193075829510116964445377333489194558265791644410348354321184878784714969031083659400651595088289645985 + (4565216168206587546933362889776860228914546115507247381605258587103645774849129783034777096220768 : Int) * 3) * (579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955 : Int) = (193089525158621584208018133577863888846478388048694876063329694560476279968408206790000699419578308289 : Int) * 3 * 193075829510116964445377333489194558265791644410348354321184878784714969031083659400651595088289645985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH2)) = N3.frac (193089525158621584208018133577863888846478388048694876063329694560476279968408206790000699419578308289) (579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (193089525158621584208018133577863888846478388048694876063329694560476279968408206790000699419578308289 : Int) * 579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955 = (193089525158621584208018133577863888846478388048694876063329694560476279968408206790000699419578308289 : Int) * 579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH2)) = q11EdgeS004G023082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 1 4 q11EdgeS004G023082F03LogH2 q11EdgeS004G023082F03LogH1 q11EdgeS004G023082F03LogH2_exact hBridge32
theorem q11EdgeS004G023082F03LogH0_exact : hsum (q11EdgeS004G023082F03LogY ^ 2) 0 6 = q11EdgeS004G023082F03LogH0 := by
  have hBridge1 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt2 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge6 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge8 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F03LogH0 = N3.frac (913717238123076083689654965934770096924464317304419678055243532317021404092116141065106706476223989232990980195754630978517612) (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F03LogH1 = N3.frac (193089525158621584208018133577863888846478388048694876063329694560476279968408206790000699419578308289) (579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955) := rfl
  have hInt19 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (559414299964305762729 : Int) * (193089525158621584208018133577863888846478388048694876063329694560476279968408206790000699419578308289 : Int) * (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 : Int) = (36005680515683499723020985281581438997910556371186679976923537047892072428396500239907900449322629130445584193722549320227 : Int) * 4732240357380852235299241 * 579227488530350893336132000467583674797374933231045062963554636354144907093250978201954785264868937955 := rfl
  have hBridge23 : ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH1) = N3.frac (36005680515683499723020985281581438997910556371186679976923537047892072428396500239907900449322629130445584193722549320227) (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 + (36005680515683499723020985281581438997910556371186679976923537047892072428396500239907900449322629130445584193722549320227 : Int) * 1) * (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 : Int) = (913717238123076083689654965934770096924464317304419678055243532317021404092116141065106706476223989232990980195754630978517612 : Int) * 1 * 913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH1)) = N3.frac (913717238123076083689654965934770096924464317304419678055243532317021404092116141065106706476223989232990980195754630978517612) (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (913717238123076083689654965934770096924464317304419678055243532317021404092116141065106706476223989232990980195754630978517612 : Int) * 913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 = (913717238123076083689654965934770096924464317304419678055243532317021404092116141065106706476223989232990980195754630978517612 : Int) * 913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082F03LogY ^ 2) * q11EdgeS004G023082F03LogH1)) = q11EdgeS004G023082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 0 5 q11EdgeS004G023082F03LogH1 q11EdgeS004G023082F03LogH0 q11EdgeS004G023082F03LogH1_exact hBridge32
theorem q11EdgeS004G023082F03LogP0_exact : (q11EdgeS004G023082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082F03LogP0 := by
  have hBridge1 : q11EdgeS004G023082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082F03LogP1_exact : (q11EdgeS004G023082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082F03LogP1 := by
  have hBridge1 : q11EdgeS004G023082F03LogP1 = N3.frac (559414299964305762729) (4732240357380852235299241) := rfl
  have hBridge2 : q11EdgeS004G023082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt4 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge8 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge10 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (559414299964305762729 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 1 * 4732240357380852235299241 := rfl
  have hBridge15 : (q11EdgeS004G023082F03LogP0 * (q11EdgeS004G023082F03LogY ^ 2)) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (559414299964305762729 : Int) * 4732240357380852235299241 = (559414299964305762729 : Int) * 4732240357380852235299241 := rfl
  have hBridge19 : (q11EdgeS004G023082F03LogP0 * (q11EdgeS004G023082F03LogY ^ 2)) = q11EdgeS004G023082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 0 q11EdgeS004G023082F03LogP0 q11EdgeS004G023082F03LogP1 q11EdgeS004G023082F03LogP0_exact hBridge19
theorem q11EdgeS004G023082F03LogP2_exact : (q11EdgeS004G023082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082F03LogP2 := by
  have hBridge1 : q11EdgeS004G023082F03LogP2 = N3.frac (312944359004554266487293327974358445527441) (22394098800024056085018504888470502432396815176081) := rfl
  have hBridge2 : q11EdgeS004G023082F03LogP1 = N3.frac (559414299964305762729) (4732240357380852235299241) := rfl
  have hBridge3 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt4 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge8 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge10 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge9.trans hBridge8
  have hInt11 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22394098800024056085018504888470502432396815176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (559414299964305762729 : Int) * (559414299964305762729 : Int) * (22394098800024056085018504888470502432396815176081 : Int) = (312944359004554266487293327974358445527441 : Int) * 4732240357380852235299241 * 4732240357380852235299241 := rfl
  have hBridge15 : (q11EdgeS004G023082F03LogP1 * (q11EdgeS004G023082F03LogY ^ 2)) = N3.frac (312944359004554266487293327974358445527441) (22394098800024056085018504888470502432396815176081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22394098800024056085018504888470502432396815176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22394098800024056085018504888470502432396815176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (312944359004554266487293327974358445527441 : Int) * 22394098800024056085018504888470502432396815176081 = (312944359004554266487293327974358445527441 : Int) * 22394098800024056085018504888470502432396815176081 := rfl
  have hBridge19 : (q11EdgeS004G023082F03LogP1 * (q11EdgeS004G023082F03LogY ^ 2)) = q11EdgeS004G023082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 1 q11EdgeS004G023082F03LogP1 q11EdgeS004G023082F03LogP2 q11EdgeS004G023082F03LogP1_exact hBridge19
theorem q11EdgeS004G023082F03LogP3_exact : (q11EdgeS004G023082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082F03LogP3 := by
  have hBridge1 : q11EdgeS004G023082F03LogP3 = N3.frac (175065549520311111596073090605853335998529565647640792204546489) (105974258108647953361857204257784541784724312018802634385982222761140654521) := rfl
  have hBridge2 : q11EdgeS004G023082F03LogP2 = N3.frac (312944359004554266487293327974358445527441) (22394098800024056085018504888470502432396815176081) := rfl
  have hBridge3 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt4 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge8 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge10 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge9.trans hBridge8
  have hInt11 : (22394098800024056085018504888470502432396815176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105974258108647953361857204257784541784724312018802634385982222761140654521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (312944359004554266487293327974358445527441 : Int) * (559414299964305762729 : Int) * (105974258108647953361857204257784541784724312018802634385982222761140654521 : Int) = (175065549520311111596073090605853335998529565647640792204546489 : Int) * 22394098800024056085018504888470502432396815176081 * 4732240357380852235299241 := rfl
  have hBridge15 : (q11EdgeS004G023082F03LogP2 * (q11EdgeS004G023082F03LogY ^ 2)) = N3.frac (175065549520311111596073090605853335998529565647640792204546489) (105974258108647953361857204257784541784724312018802634385982222761140654521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105974258108647953361857204257784541784724312018802634385982222761140654521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105974258108647953361857204257784541784724312018802634385982222761140654521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175065549520311111596073090605853335998529565647640792204546489 : Int) * 105974258108647953361857204257784541784724312018802634385982222761140654521 = (175065549520311111596073090605853335998529565647640792204546489 : Int) * 105974258108647953361857204257784541784724312018802634385982222761140654521 := rfl
  have hBridge19 : (q11EdgeS004G023082F03LogP2 * (q11EdgeS004G023082F03LogY ^ 2)) = q11EdgeS004G023082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 2 q11EdgeS004G023082F03LogP2 q11EdgeS004G023082F03LogP3 q11EdgeS004G023082F03LogP2_exact hBridge19
theorem q11EdgeS004G023082F03LogP4_exact : (q11EdgeS004G023082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082F03LogP4 := by
  have hBridge1 : q11EdgeS004G023082F03LogP4 = N3.frac (97934171832771345013183125679062027452338607879520620399216369743065210456684008481) (501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561) := rfl
  have hBridge2 : q11EdgeS004G023082F03LogP3 = N3.frac (175065549520311111596073090605853335998529565647640792204546489) (105974258108647953361857204257784541784724312018802634385982222761140654521) := rfl
  have hBridge3 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt4 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge8 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge10 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge9.trans hBridge8
  have hInt11 : (105974258108647953361857204257784541784724312018802634385982222761140654521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175065549520311111596073090605853335998529565647640792204546489 : Int) * (559414299964305762729 : Int) * (501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561 : Int) = (97934171832771345013183125679062027452338607879520620399216369743065210456684008481 : Int) * 105974258108647953361857204257784541784724312018802634385982222761140654521 * 4732240357380852235299241 := rfl
  have hBridge15 : (q11EdgeS004G023082F03LogP3 * (q11EdgeS004G023082F03LogY ^ 2)) = N3.frac (97934171832771345013183125679062027452338607879520620399216369743065210456684008481) (501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97934171832771345013183125679062027452338607879520620399216369743065210456684008481 : Int) * 501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561 = (97934171832771345013183125679062027452338607879520620399216369743065210456684008481 : Int) * 501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561 := rfl
  have hBridge19 : (q11EdgeS004G023082F03LogP3 * (q11EdgeS004G023082F03LogY ^ 2)) = q11EdgeS004G023082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 3 q11EdgeS004G023082F03LogP3 q11EdgeS004G023082F03LogP4 q11EdgeS004G023082F03LogP3_exact hBridge19
theorem q11EdgeS004G023082F03LogP5_exact : (q11EdgeS004G023082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082F03LogP5 := by
  have hBridge1 : q11EdgeS004G023082F03LogP5 = N3.frac (54785776178413813464270503701174147632868932685286422282707906822091252717902329996726249033407809704649) (2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201) := rfl
  have hBridge2 : q11EdgeS004G023082F03LogP4 = N3.frac (97934171832771345013183125679062027452338607879520620399216369743065210456684008481) (501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561) := rfl
  have hBridge3 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt4 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge8 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge10 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge9.trans hBridge8
  have hInt11 : (501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97934171832771345013183125679062027452338607879520620399216369743065210456684008481 : Int) * (559414299964305762729 : Int) * (2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201 : Int) = (54785776178413813464270503701174147632868932685286422282707906822091252717902329996726249033407809704649 : Int) * 501495661065238868689291775296609242248809466000904816418662022817441478002814699741952195034518561 * 4732240357380852235299241 := rfl
  have hBridge15 : (q11EdgeS004G023082F03LogP4 * (q11EdgeS004G023082F03LogY ^ 2)) = N3.frac (54785776178413813464270503701174147632868932685286422282707906822091252717902329996726249033407809704649) (2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54785776178413813464270503701174147632868932685286422282707906822091252717902329996726249033407809704649 : Int) * 2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201 = (54785776178413813464270503701174147632868932685286422282707906822091252717902329996726249033407809704649 : Int) * 2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201 := rfl
  have hBridge19 : (q11EdgeS004G023082F03LogP4 * (q11EdgeS004G023082F03LogY ^ 2)) = q11EdgeS004G023082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 4 q11EdgeS004G023082F03LogP4 q11EdgeS004G023082F03LogP5 q11EdgeS004G023082F03LogP4_exact hBridge19
theorem q11EdgeS004G023082F03LogP6_exact : (q11EdgeS004G023082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082F03LogP6 := by
  have hBridge1 : q11EdgeS004G023082F03LogP6 = N3.frac (30647946628848502075457256552422139136101637262987817539072305071791725208812944644561187498342619094227134315397842162227121) (11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441) := rfl
  have hBridge2 : q11EdgeS004G023082F03LogP5 = N3.frac (54785776178413813464270503701174147632868932685286422282707906822091252717902329996726249033407809704649) (2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201) := rfl
  have hBridge3 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hInt4 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge8 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge10 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge9.trans hBridge8
  have hInt11 : (2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54785776178413813464270503701174147632868932685286422282707906822091252717902329996726249033407809704649 : Int) * (559414299964305762729 : Int) * (11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441 : Int) = (30647946628848502075457256552422139136101637262987817539072305071791725208812944644561187498342619094227134315397842162227121 : Int) * 2373198006344312727766056999868801338923289368176749328247445737090840290960227907960692983313700432737300089900158203712201 * 4732240357380852235299241 := rfl
  have hBridge15 : (q11EdgeS004G023082F03LogP5 * (q11EdgeS004G023082F03LogY ^ 2)) = N3.frac (30647946628848502075457256552422139136101637262987817539072305071791725208812944644561187498342619094227134315397842162227121) (11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30647946628848502075457256552422139136101637262987817539072305071791725208812944644561187498342619094227134315397842162227121 : Int) * 11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441 = (30647946628848502075457256552422139136101637262987817539072305071791725208812944644561187498342619094227134315397842162227121 : Int) * 11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441 := rfl
  have hBridge19 : (q11EdgeS004G023082F03LogP5 * (q11EdgeS004G023082F03LogY ^ 2)) = q11EdgeS004G023082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03LogY ^ 2) 5 q11EdgeS004G023082F03LogP5 q11EdgeS004G023082F03LogP6 q11EdgeS004G023082F03LogP5_exact hBridge19
def q11EdgeS004G023082F03LogPositive : QI := ⟨((1893353441469 : Rat) / 549755813888), ((946676720735 : Rat) / 274877906944)⟩
theorem q11EdgeS004G023082F03LogPositive_exact : logPos q11EdgeS004G023082F03LogArgument q11EdgeS004G023082F03LogK = q11EdgeS004G023082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082F03LogArgument q11EdgeS004G023082F03LogK q11EdgeS004G023082F03LogDown q11EdgeS004G023082F03LogUp q11EdgeS004G023082F03LogY q11EdgeS004G023082F03LogH0 q11EdgeS004G023082F03LogP6 q11EdgeS004G023082F03LogPositive
    q11EdgeS004G023082F03LogDown_exact q11EdgeS004G023082F03LogUp_exact q11EdgeS004G023082F03LogY_exact q11EdgeS004G023082F03LogH0_exact q11EdgeS004G023082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F03LogDown = N3.frac (1075859687053) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082F03LogUp = N3.frac (537929843527) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G023082F03LogY = N3.frac (-23651940723) (2175371314829) := rfl
  have hBridge7 : q11EdgeS004G023082F03LogH0 = N3.frac (913717238123076083689654965934770096924464317304419678055243532317021404092116141065106706476223989232990980195754630978517612) (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385) := rfl
  have hBridge8 : q11EdgeS004G023082F03LogP6 = N3.frac (30647946628848502075457256552422139136101637262987817539072305071791725208812944644561187498342619094227134315397842162227121) (11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1075859687053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1075859687052 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2175371314829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2175371314828 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-23651940723 : Int) * 1 < (0 : Int) * 2175371314829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23651940722 rfl
  have hBridge16 : q11EdgeS004G023082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G023082F03LogY) = N3.frac (23651940723) (2175371314829) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-23651940723) (2175371314829))
  have hInt18 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-23651940723 : Int) * (913717238123076083689654965934770096924464317304419678055243532317021404092116141065106706476223989232990980195754630978517612 : Int) * (1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165 : Int) = (-21611185953670271309846706382611766617090394641412797371277363945691325093508960600103409905245410002209292899583655468156638045435513476 : Int) * 2175371314829 * 913681232442560400189931944949488515485466406748048491375266608779973512019687744564866798575774666603860534611560908429197385 := rfl
  have hBridge22 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogH0) = N3.frac (-21611185953670271309846706382611766617090394641412797371277363945691325093508960600103409905245410002209292899583655468156638045435513476) (1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21611185953670271309846706382611766617090394641412797371277363945691325093508960600103409905245410002209292899583655468156638045435513476 : Int) * (1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165 : Int) = (-43222371907340542619693412765223533234180789282825594742554727891382650187017921200206819810490820004418585799167310936313276090871026952 : Int) * 1 * 1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogH0)) = N3.frac (-43222371907340542619693412765223533234180789282825594742554727891382650187017921200206819810490820004418585799167310936313276090871026952) (1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24430601922445726846147719899881242427163459213109635419510196154750411180182454356759564901723918855938392817729589125026943245782896157225515502692772041470589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23651940723 : Int) * (30647946628848502075457256552422139136101637262987817539072305071791725208812944644561187498342619094227134315397842162227121 : Int) * (24430601922445726846147719899881242427163459213109635419510196154750411180182454356759564901723918855938392817729589125026943245782896157225515502692772041470589 : Int) = (724883416947192452836057505098091776919934353847435822305277895968990144040748563928241511057288287561228132325948948983106015554948483 : Int) * 2175371314829 * 11230543381678336493287223216066613251775295234672711911087799689749253187669975620622326139687254553057721709593499690588423380434947288656277739441 := rfl
  have hBridge32 : ((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) = N3.frac (724883416947192452836057505098091776919934353847435822305277895968990144040748563928241511057288287561228132325948948983106015554948483) (24430601922445726846147719899881242427163459213109635419510196154750411180182454356759564901723918855938392817729589125026943245782896157225515502692772041470589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2175371314829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-23651940723 : Int) * (-23651940723 : Int) * (4732240357380852235299241 : Int) = (559414299964305762729 : Int) * 2175371314829 * 2175371314829 := rfl
  have hBridge37 : (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) = N3.frac (559414299964305762729) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G023082F03LogY ^ 2) = (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogY) := pow_two q11EdgeS004G023082F03LogY
  have hBridge39 : (q11EdgeS004G023082F03LogY ^ 2) = N3.frac (559414299964305762729) (4732240357380852235299241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4732240357380852235299241 - (559414299964305762729 : Int) * 1) * (4732240357380852235299241 : Int) = (4731680943080887929536512 : Int) * 1 * 4732240357380852235299241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2)) = N3.frac (4731680943080887929536512) (4732240357380852235299241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24430601922445726846147719899881242427163459213109635419510196154750411180182454356759564901723918855938392817729589125026943245782896157225515502692772041470589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4732240357380852235299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24427713897527289321372570578693324577430978240567022961223943956622135766313811414860429993803561526877449601621475221956934575220130184498001403803903404802048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4731680943080887929536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (724883416947192452836057505098091776919934353847435822305277895968990144040748563928241511057288287561228132325948948983106015554948483 : Int) * 4732240357380852235299241 * (24427713897527289321372570578693324577430978240567022961223943956622135766313811414860429993803561526877449601621475221956934575220130184498001403803903404802048 : Int) = (724883416947192452836057505098091776919934353847435822305277895968990144040748563928241511057288287561228132325948948983106015554948483 : Int) * 24430601922445726846147719899881242427163459213109635419510196154750411180182454356759564901723918855938392817729589125026943245782896157225515502692772041470589 * (4731680943080887929536512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) / ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2))) = N3.frac (724883416947192452836057505098091776919934353847435822305277895968990144040748563928241511057288287561228132325948948983106015554948483) (24427713897527289321372570578693324577430978240567022961223943956622135766313811414860429993803561526877449601621475221956934575220130184498001403803903404802048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24427713897527289321372570578693324577430978240567022961223943956622135766313811414860429993803561526877449601621475221956934575220130184498001403803903404802048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12213856948763644660686285289346662288715489120283511480611971978311067883156905707430214996901780763438724800810737610978467287610065092249000701901951702401024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (724883416947192452836057505098091776919934353847435822305277895968990144040748563928241511057288287561228132325948948983106015554948483 : Int) * (12213856948763644660686285289346662288715489120283511480611971978311067883156905707430214996901780763438724800810737610978467287610065092249000701901951702401024 : Int) = (724883416947192452836057505098091776919934353847435822305277895968990144040748563928241511057288287561228132325948948983106015554948483 : Int) * 1 * 24427713897527289321372570578693324577430978240567022961223943956622135766313811414860429993803561526877449601621475221956934575220130184498001403803903404802048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) / ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2)))) = N3.frac (724883416947192452836057505098091776919934353847435822305277895968990144040748563928241511057288287561228132325948948983106015554948483) (12213856948763644660686285289346662288715489120283511480611971978311067883156905707430214996901780763438724800810737610978467287610065092249000701901951702401024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G023082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G023082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G023082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G023082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((537929843527 : Int) * 1099511627776 - (1075859687053 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G023082F03LogUp - q11EdgeS004G023082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075859687053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1075859687053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1075859687053 : Int) = (1 : Int) * 1099511627776 * (1075859687053 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G023082F03LogUp - q11EdgeS004G023082F03LogDown) / q11EdgeS004G023082F03LogDown) = N3.frac (1) (1075859687053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12213856948763644660686285289346662288715489120283511480611971978311067883156905707430214996901780763438724800810737610978467287610065092249000701901951702401024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-43222371907340542619693412765223533234180789282825594742554727891382650187017921200206819810490820004418585799167310936313276090871026952 : Int) * 12213856948763644660686285289346662288715489120283511480611971978311067883156905707430214996901780763438724800810737610978467287610065092249000701901951702401024 - (724883416947192452836057505098091776919934353847435822305277895968990144040748563928241511057288287561228132325948948983106015554948483 : Int) * 1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165) * (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 : Int) = (-102257236734358987749062526715533249326493563862697296842932693347142093965570630248547511913626239416428479590364572807252257656577074801783787142973918065201667 : Int) * 1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165 * 12213856948763644660686285289346662288715489120283511480611971978311067883156905707430214996901780763438724800810737610978467287610065092249000701901951702401024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) / ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2))))) = N3.frac (-102257236734358987749062526715533249326493563862697296842932693347142093965570630248547511913626239416428479590364572807252257656577074801783787142973918065201667) (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G023082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-102257236734358987749062526715533249326493563862697296842932693347142093965570630248547511913626239416428479590364572807252257656577074801783787142973918065201667 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240) * (89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000 : Int) = (308891177001511061539617124493700997832995549758128765127818675344069051865743313680041378393518041615111590002406566698663057656957451149020995318807220600661999695505022517833 : Int) * 4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) / ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2))))) + ((q11EdgeS004G023082F03LogK : Rat) * L2.lo)) = N3.frac (308891177001511061539617124493700997832995549758128765127818675344069051865743313680041378393518041615111590002406566698663057656957451149020995318807220600661999695505022517833) (89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12213856948763644660686285289346662288715489120283511480611971978311067883156905707430214996901780763438724800810737610978467287610065092249000701901951702401024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-43222371907340542619693412765223533234180789282825594742554727891382650187017921200206819810490820004418585799167310936313276090871026952 : Int) * 12213856948763644660686285289346662288715489120283511480611971978311067883156905707430214996901780763438724800810737610978467287610065092249000701901951702401024 + (724883416947192452836057505098091776919934353847435822305277895968990144040748563928241511057288287561228132325948948983106015554948483 : Int) * 1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165) * (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 : Int) = (-102257236734358987749061968555302199988304880098418371312264464997689631439987455184567615791215328040034254844401058695270835510915183821093070151341940754869757 : Int) * 1987595943953153788980420676412798077922654384487812364812863589192110934406060964228091786097030841077269207265294116153640784460618522165 * 12213856948763644660686285289346662288715489120283511480611971978311067883156905707430214996901780763438724800810737610978467287610065092249000701901951702401024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) / ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2))))) = N3.frac (-102257236734358987749061968555302199988304880098418371312264464997689631439987455184567615791215328040034254844401058695270835510915183821093070151341940754869757) (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1075859687053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-102257236734358987749061968555302199988304880098418371312264464997689631439987455184567615791215328040034254844401058695270835510915183821093070151341940754869757 : Int) * 1075859687053 + (1 : Int) * 4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240) * (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 : Int) = (-102257236729988218045668153781680751289673114932067287690434749123152328258834535876034862882137885425878491672494373432324386192668214231030917676395111383559677 : Int) * 4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 * 1075859687053 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) / ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2))))) + ((q11EdgeS004G023082F03LogUp - q11EdgeS004G023082F03LogDown) / q11EdgeS004G023082F03LogDown)) = N3.frac (-102257236729988218045668153781680751289673114932067287690434749123152328258834535876034862882137885425878491672494373432324386192668214231030917676395111383559677) (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G023082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-102257236729988218045668153781680751289673114932067287690434749123152328258834535876034862882137885425878491672494373432324386192668214231030917676395111383559677 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240) * (89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000 : Int) = (308891177001594427356246649631797282966522190614158701614220715077584515223800605482080743298046953157572091707326498631962073020755011468385284011190570629352744407403087265207 : Int) * 4702334925274003194364219836398464981155463311309151920035609211649761135015408697360632773807185593923909048312133980226709905729875060515865270232251405424394240 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) / ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2))))) + ((q11EdgeS004G023082F03LogUp - q11EdgeS004G023082F03LogDown) / q11EdgeS004G023082F03LogDown)) + ((q11EdgeS004G023082F03LogK : Rat) * L2.hi)) = N3.frac (308891177001594427356246649631797282966522190614158701614220715077584515223800605482080743298046953157572091707326498631962073020755011468385284011190570629352744407403087265207) (89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3786706882938 : Int) * 89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000 ≤ (308891177001511061539617124493700997832995549758128765127818675344069051865743313680041378393518041615111590002406566698663057656957451149020995318807220600661999695505022517833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62698541087978910452991720536121303988058743666305730056662829257723089407190596720328326345374808553188806786408493779392337960970617527524428989202004929543658966095818129408 rfl
  have hInt115 : (308891177001511061539617124493700997832995549758128765127818675344069051865743313680041378393518041615111590002406566698663057656957451149020995318807220600661999695505022517833 : Int) * 1099511627776 < ((3786706882938 : Int)+1) * 89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26991379819499482994201803565106742069746571567099419785324956303833939077447783279988918638435341477403330518128973800005052513918662038589334252227350795256341033904181870591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) / ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2))))) + ((q11EdgeS004G023082F03LogK : Rat) * L2.lo))) = N3.frac (3786706882938) 1099511627776 := root129_rdn_cert (3786706882938 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3786706882940 : Int)-1) * 89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000 < (308891177001594427356246649631797282966522190614158701614220715077584515223800605482080743298046953157572091707326498631962073020755011468385284011190570629352744407403087265207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64670304923705231535955853417399657005074959582701377178891423380622095249074679327841445865825828284734257210594066587083315167856811648218388793509669489448983935524779589631 rfl
  have hInt119 : (308891177001594427356246649631797282966522190614158701614220715077584515223800605482080743298046953157572091707326498631962073020755011468385284011190570629352744407403087265207 : Int) * 1099511627776 ≤ (3786706882940 : Int) * 89689920907478393447193524101228046057805315233405149841987785561557028484638380000317244983810150030592137304537467579397390474889279566113763241429355724800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25019615983773161911237670683828389052730355650703772663096362180934933235563700672475799117984321745857880093943400992314075307032467917895374447919686235351016064475220410368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) / ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2))))) + ((q11EdgeS004G023082F03LogUp - q11EdgeS004G023082F03LogDown) / q11EdgeS004G023082F03LogDown)) + ((q11EdgeS004G023082F03LogK : Rat) * L2.hi))) = N3.frac (3786706882940) 1099511627776 := root129_rup_cert (3786706882940 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G023082F03LogPositive.lo = N3.frac (1893353441469) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G023082F03LogPositive.hi = N3.frac (946676720735) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3786706882938 : Int) * 549755813888 = (1893353441469 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) / ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2))))) + ((q11EdgeS004G023082F03LogK : Rat) * L2.lo))) = q11EdgeS004G023082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3786706882940 : Int) * 274877906944 = (946676720735 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G023082F03LogY * q11EdgeS004G023082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F03LogY) * q11EdgeS004G023082F03LogP6) / ((1 : Rat) - (q11EdgeS004G023082F03LogY ^ 2))))) + ((q11EdgeS004G023082F03LogUp - q11EdgeS004G023082F03LogDown) / q11EdgeS004G023082F03LogDown)) + ((q11EdgeS004G023082F03LogK : Rat) * L2.hi))) = q11EdgeS004G023082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G023082F03LogValue : QI := ⟨((1893353441469 : Rat) / 549755813888), ((946676720735 : Rat) / 274877906944)⟩
theorem q11EdgeS004G023082F03LogValue_exact : logI q11EdgeS004G023082F03LogArgument = q11EdgeS004G023082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082F03LogArgument q11EdgeS004G023082F03LogK q11EdgeS004G023082F03LogPositive q11EdgeS004G023082F03LogValue q11EdgeS004G023082F03LogK_exact q11EdgeS004G023082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F03LogArgument = N3.frac (4175864761807706394299807619679735180653001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (4175864761807706394299807619679735180653001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4175864761807706394299807619679735180653000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082F03LogPositive.lo = N3.frac (1893353441469) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G023082F03LogPositive.hi = N3.frac (946676720735) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G023082F03LogValue.lo = N3.frac (1893353441469) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G023082F03LogValue.hi = N3.frac (946676720735) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1893353441469 : Int) * 549755813888 = (1893353441469 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G023082F03LogPositive.lo = q11EdgeS004G023082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (946676720735 : Int) * 274877906944 = (946676720735 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G023082F03LogPositive.hi = q11EdgeS004G023082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082F03AtanMagnitude : Rat := ((2022255025863789201501 : Rat) / 293852636837500000000)
def q11EdgeS004G023082F03AtanReduced : Rat := ((293852636837500000000 : Rat) / 2022255025863789201501)
def q11EdgeS004G023082F03AtanRatio : Rat := ((-846844478513789201501 : Rat) / 8382872740292656806004)
def q11EdgeS004G023082F03AtanDown : Rat := ((-111073540049 : Rat) / 1099511627776)
def q11EdgeS004G023082F03AtanUp : Rat := ((-6942096253 : Rat) / 68719476736)
def q11EdgeS004G023082F03AtanIndex : Nat := 1
theorem q11EdgeS004G023082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082F03AtanArgument = q11EdgeS004G023082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082F03AtanArgument = N3.frac (2022255025863789201501) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (0 : Int) * 293852636837500000000 ≤ (2022255025863789201501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2022255025863789201501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082F03AtanMagnitude = N3.frac (2022255025863789201501) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2022255025863789201501 : Int) * 293852636837500000000 = (2022255025863789201501 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082F03AtanArgument = q11EdgeS004G023082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082F03AtanMagnitude = q11EdgeS004G023082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G023082F03AtanMagnitude = N3.frac (2022255025863789201501) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (1 : Int) * 293852636837500000000 < (2022255025863789201501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1728402389026289201500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2022255025863789201501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2022255025863789201501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293852636837500000000 * (2022255025863789201501 : Int) = (293852636837500000000 : Int) * 1 * (2022255025863789201501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082F03AtanMagnitude) = N3.frac (293852636837500000000) (2022255025863789201501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082F03AtanReduced = N3.frac (293852636837500000000) (2022255025863789201501) := rfl
  have hInt14 : (2022255025863789201501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2022255025863789201501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293852636837500000000 : Int) * 2022255025863789201501 = (293852636837500000000 : Int) * 2022255025863789201501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082F03AtanMagnitude) = q11EdgeS004G023082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082F03AtanIndex_exact : atIdx q11EdgeS004G023082F03AtanReduced = q11EdgeS004G023082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G023082F03AtanReduced = N3.frac (293852636837500000000) (2022255025863789201501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2022255025863789201501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2022255025863789201500 rfl
  have hInt12 : (1 : Int) * 2022255025863789201501 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328566068836210798499 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2022255025863789201501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2022255025863789201500 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (293852636837500000000 : Int) * 8 < (3 : Int) * 2022255025863789201501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3715943982891367604502 rfl
  have hBridge25 : q11EdgeS004G023082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G023082F03AtanIndex]
theorem q11EdgeS004G023082F03AtanRatio_exact : (q11EdgeS004G023082F03AtanReduced - (q11EdgeS004G023082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082F03AtanReduced * ((q11EdgeS004G023082F03AtanIndex : Rat) / 4)) = q11EdgeS004G023082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G023082F03AtanReduced = N3.frac (293852636837500000000) (2022255025863789201501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G023082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G023082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G023082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2022255025863789201501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8089020103455156806004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293852636837500000000 : Int) * 4 - (1 : Int) * 2022255025863789201501) * (8089020103455156806004 : Int) = (-846844478513789201501 : Int) * 2022255025863789201501 * 4 := rfl
  have hBridge16 : (q11EdgeS004G023082F03AtanReduced - ((q11EdgeS004G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-846844478513789201501) (8089020103455156806004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2022255025863789201501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2022255025863789201501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293852636837500000000 : Int) * (1 : Int) * (2022255025863789201501 : Int) = (73463159209375000000 : Int) * 2022255025863789201501 * 4 := rfl
  have hBridge22 : (q11EdgeS004G023082F03AtanReduced * ((q11EdgeS004G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (73463159209375000000) (2022255025863789201501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2022255025863789201501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2022255025863789201501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2022255025863789201501 + (73463159209375000000 : Int) * 1) * (2022255025863789201501 : Int) = (2095718185073164201501 : Int) * 1 * 2022255025863789201501 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082F03AtanReduced * ((q11EdgeS004G023082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2095718185073164201501) (2022255025863789201501) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8089020103455156806004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2022255025863789201501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8382872740292656806004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2095718185073164201501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-846844478513789201501 : Int) * 2022255025863789201501 * (8382872740292656806004 : Int) = (-846844478513789201501 : Int) * 8089020103455156806004 * (2095718185073164201501 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082F03AtanReduced - ((q11EdgeS004G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082F03AtanReduced * ((q11EdgeS004G023082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-846844478513789201501) (8382872740292656806004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082F03AtanRatio = N3.frac (-846844478513789201501) (8382872740292656806004) := rfl
  have hInt35 : (8382872740292656806004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8382872740292656806004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-846844478513789201501 : Int) * 8382872740292656806004 = (-846844478513789201501 : Int) * 8382872740292656806004 := rfl
  have hBridge38 : ((q11EdgeS004G023082F03AtanReduced - ((q11EdgeS004G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082F03AtanReduced * ((q11EdgeS004G023082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082F03AtanDown_exact : rdn q11EdgeS004G023082F03AtanRatio = q11EdgeS004G023082F03AtanDown := by
  have hBridge1 : q11EdgeS004G023082F03AtanRatio = N3.frac (-846844478513789201501) (8382872740292656806004) := rfl
  have hInt2 : 0 < (8382872740292656806004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-111073540049 : Int) * 8382872740292656806004 ≤ (-846844478513789201501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 752569518201945162420 rfl
  have hInt4 : (-846844478513789201501 : Int) * 1099511627776 < ((-111073540049 : Int)+1) * 8382872740292656806004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7630303222090711643583 rfl
  have hBridge5 : (rdn q11EdgeS004G023082F03AtanRatio) = N3.frac (-111073540049) 1099511627776 := root129_rdn_cert (-111073540049 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111073540049 : Int) * 1099511627776 = (-111073540049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082F03AtanRatio) = q11EdgeS004G023082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082F03AtanUp_exact : rup q11EdgeS004G023082F03AtanRatio = q11EdgeS004G023082F03AtanUp := by
  have hBridge1 : q11EdgeS004G023082F03AtanRatio = N3.frac (-846844478513789201501) (8382872740292656806004) := rfl
  have hInt2 : 0 < (8382872740292656806004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-111073540048 : Int)-1) * 8382872740292656806004 < (-846844478513789201501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752569518201945162419 rfl
  have hInt4 : (-846844478513789201501 : Int) * 1099511627776 ≤ (-111073540048 : Int) * 8382872740292656806004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7630303222090711643584 rfl
  have hBridge5 : (rup q11EdgeS004G023082F03AtanRatio) = N3.frac (-111073540048) 1099511627776 := root129_rup_cert (-111073540048 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082F03AtanUp = N3.frac (-6942096253) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111073540048 : Int) * 68719476736 = (-6942096253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082F03AtanRatio) = q11EdgeS004G023082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082F03AtanH0 : Rat := ((8917243850587212885505528090663540737330742134801517330993790628441574554543458772314471441156391441243377617804710719678053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G023082F03AtanH1 : Rat := ((2452068137810016828447147206659380144546792658778708124316416782712924167771312184043682947408460987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G023082F03AtanH2 : Rat := ((1215569908528715333964156941600372713951401653955841134677877749767997101093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G023082F03AtanH3 : Rat := ((143549802596460910441562723252516131371666591316735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G023082F03AtanH4 : Rat := ((13187148034069769659466327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G023082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082F03AtanP1 : Rat := ((12337331299016806922401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G023082F03AtanP2 : Rat := ((152209743581699732540555725530438593235604801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G023082F03AtanP3 : Rat := ((1877862033505826651241580674648825008187563128571972912400710047201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G023082F03AtanP4 : Rat := ((23167806041206782924708026958087259543789757878507799149496663229838857348479608254249601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G023082F03AtanP5 : Rat := ((285828898601731106226435082835556127977400229600685330984813422327532249708905952681602757566821751122492212001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G023082F03AtanP6 : Rat := ((3526365816882638416548053920765379870138910616188917596549731430531049813864091124392833219599185749484244738746995380551827647934401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G023082F03AtanH6_exact : hsum (-q11EdgeS004G023082F03AtanDown ^ 2) 6 0 = q11EdgeS004G023082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge8 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (-12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082F03AtanH5_exact : hsum (-q11EdgeS004G023082F03AtanDown ^ 2) 5 1 = q11EdgeS004G023082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge8 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (-12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12337331299016806922401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH6)) = q11EdgeS004G023082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F03AtanDown ^ 2) 5 0 q11EdgeS004G023082F03AtanH6 q11EdgeS004G023082F03AtanH5 q11EdgeS004G023082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_80181b1f20c83f9a : q11EdgeS004G023082F03AtanH4 = N3.frac (13187148034069769659466327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanH4_exact : hsum (-q11EdgeS004G023082F03AtanDown ^ 2) 4 2 = q11EdgeS004G023082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge8 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (-12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F03AtanH4 = N3.frac (13187148034069769659466327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80181b1f20c83f9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12337331299016806922401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12337331299016806922401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH5) = N3.frac (-12337331299016806922401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12337331299016806922401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13187148034069769659466327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH5)) = N3.frac (13187148034069769659466327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13187148034069769659466327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13187148034069769659466327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH5)) = q11EdgeS004G023082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F03AtanDown ^ 2) 4 1 q11EdgeS004G023082F03AtanH5 q11EdgeS004G023082F03AtanH4 q11EdgeS004G023082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8bb0ce3ecdcd7aa1 : q11EdgeS004G023082F03AtanH3 = N3.frac (143549802596460910441562723252516131371666591316735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanH3_exact : hsum (-q11EdgeS004G023082F03AtanDown ^ 2) 3 3 = q11EdgeS004G023082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge8 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (-12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F03AtanH3 = N3.frac (143549802596460910441562723252516131371666591316735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8bb0ce3ecdcd7aa1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F03AtanH4 = N3.frac (13187148034069769659466327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80181b1f20c83f9a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12337331299016806922401 : Int) * (13187148034069769659466327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-162694214185496922943153598056555367752961491127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH4) = N3.frac (-162694214185496922943153598056555367752961491127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-162694214185496922943153598056555367752961491127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143549802596460910441562723252516131371666591316735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH4)) = N3.frac (143549802596460910441562723252516131371666591316735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143549802596460910441562723252516131371666591316735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143549802596460910441562723252516131371666591316735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH4)) = q11EdgeS004G023082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F03AtanDown ^ 2) 3 2 q11EdgeS004G023082F03AtanH4 q11EdgeS004G023082F03AtanH3 q11EdgeS004G023082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_928a3bd7daaf21a1 : q11EdgeS004G023082F03AtanH2 = N3.frac (1215569908528715333964156941600372713951401653955841134677877749767997101093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanH2_exact : hsum (-q11EdgeS004G023082F03AtanDown ^ 2) 2 4 = q11EdgeS004G023082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge8 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (-12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F03AtanH2 = N3.frac (1215569908528715333964156941600372713951401653955841134677877749767997101093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_928a3bd7daaf21a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F03AtanH3 = N3.frac (143549802596460910441562723252516131371666591316735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8bb0ce3ecdcd7aa1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12337331299016806922401 : Int) * (143549802596460910441562723252516131371666591316735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1771021472541001287413645282893963503408937315792560660079069545557680735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH3) = N3.frac (-1771021472541001287413645282893963503408937315792560660079069545557680735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1771021472541001287413645282893963503408937315792560660079069545557680735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215569908528715333964156941600372713951401653955841134677877749767997101093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH3)) = N3.frac (1215569908528715333964156941600372713951401653955841134677877749767997101093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215569908528715333964156941600372713951401653955841134677877749767997101093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215569908528715333964156941600372713951401653955841134677877749767997101093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH3)) = q11EdgeS004G023082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F03AtanDown ^ 2) 2 3 q11EdgeS004G023082F03AtanH3 q11EdgeS004G023082F03AtanH2 q11EdgeS004G023082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fcdae39311ca93a8 : q11EdgeS004G023082F03AtanH1 = N3.frac (2452068137810016828447147206659380144546792658778708124316416782712924167771312184043682947408460987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanH1_exact : hsum (-q11EdgeS004G023082F03AtanDown ^ 2) 1 5 = q11EdgeS004G023082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge8 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (-12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F03AtanH1 = N3.frac (2452068137810016828447147206659380144546792658778708124316416782712924167771312184043682947408460987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fcdae39311ca93a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F03AtanH2 = N3.frac (1215569908528715333964156941600372713951401653955841134677877749767997101093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_928a3bd7daaf21a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12337331299016806922401 : Int) * (1215569908528715333964156941600372713951401653955841134677877749767997101093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14996888678634316719102863966452547819331064543225824972416274321739615505327651232838263003284293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH2) = N3.frac (-14996888678634316719102863966452547819331064543225824972416274321739615505327651232838263003284293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14996888678634316719102863966452547819331064543225824972416274321739615505327651232838263003284293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452068137810016828447147206659380144546792658778708124316416782712924167771312184043682947408460987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH2)) = N3.frac (2452068137810016828447147206659380144546792658778708124316416782712924167771312184043682947408460987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452068137810016828447147206659380144546792658778708124316416782712924167771312184043682947408460987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452068137810016828447147206659380144546792658778708124316416782712924167771312184043682947408460987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH2)) = q11EdgeS004G023082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F03AtanDown ^ 2) 1 4 q11EdgeS004G023082F03AtanH2 q11EdgeS004G023082F03AtanH1 q11EdgeS004G023082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a6b017b753ed5976 : q11EdgeS004G023082F03AtanH0 = N3.frac (8917243850587212885505528090663540737330742134801517330993790628441574554543458772314471441156391441243377617804710719678053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanH0_exact : hsum (-q11EdgeS004G023082F03AtanDown ^ 2) 0 6 = q11EdgeS004G023082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge8 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (-12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F03AtanH0 = N3.frac (8917243850587212885505528090663540737330742134801517330993790628441574554543458772314471441156391441243377617804710719678053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6b017b753ed5976
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F03AtanH1 = N3.frac (2452068137810016828447147206659380144546792658778708124316416782712924167771312184043682947408460987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fcdae39311ca93a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12337331299016806922401 : Int) * (2452068137810016828447147206659380144546792658778708124316416782712924167771312184043682947408460987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30251976983925377652231840326895407221688437351742140964444041971769455744895967077249707959286144682026873080859344869787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH1) = N3.frac (-30251976983925377652231840326895407221688437351742140964444041971769455744895967077249707959286144682026873080859344869787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30251976983925377652231840326895407221688437351742140964444041971769455744895967077249707959286144682026873080859344869787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8917243850587212885505528090663540737330742134801517330993790628441574554543458772314471441156391441243377617804710719678053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH1)) = N3.frac (8917243850587212885505528090663540737330742134801517330993790628441574554543458772314471441156391441243377617804710719678053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8917243850587212885505528090663540737330742134801517330993790628441574554543458772314471441156391441243377617804710719678053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8917243850587212885505528090663540737330742134801517330993790628441574554543458772314471441156391441243377617804710719678053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082F03AtanDown ^ 2)) * q11EdgeS004G023082F03AtanH1)) = q11EdgeS004G023082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F03AtanDown ^ 2) 0 5 q11EdgeS004G023082F03AtanH1 q11EdgeS004G023082F03AtanH0 q11EdgeS004G023082F03AtanH1_exact hBridge33
theorem q11EdgeS004G023082F03AtanP0_exact : (q11EdgeS004G023082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G023082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1346330c42ce6a3e : q11EdgeS004G023082F03AtanP1 = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanP1_exact : (q11EdgeS004G023082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G023082F03AtanP1 = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1346330c42ce6a3e
  have hBridge2 : q11EdgeS004G023082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge10 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12337331299016806922401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F03AtanP0 * (q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12337331299016806922401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12337331299016806922401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F03AtanP0 * (q11EdgeS004G023082F03AtanDown ^ 2)) = q11EdgeS004G023082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03AtanDown ^ 2) 0 q11EdgeS004G023082F03AtanP0 q11EdgeS004G023082F03AtanP1 q11EdgeS004G023082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3d09cf81f66f9992 : q11EdgeS004G023082F03AtanP2 = N3.frac (152209743581699732540555725530438593235604801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanP2_exact : (q11EdgeS004G023082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G023082F03AtanP2 = N3.frac (152209743581699732540555725530438593235604801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d09cf81f66f9992
  have hBridge2 : q11EdgeS004G023082F03AtanP1 = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1346330c42ce6a3e
  have hBridge3 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge10 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12337331299016806922401 : Int) * (12337331299016806922401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (152209743581699732540555725530438593235604801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F03AtanP1 * (q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (152209743581699732540555725530438593235604801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152209743581699732540555725530438593235604801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (152209743581699732540555725530438593235604801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F03AtanP1 * (q11EdgeS004G023082F03AtanDown ^ 2)) = q11EdgeS004G023082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03AtanDown ^ 2) 1 q11EdgeS004G023082F03AtanP1 q11EdgeS004G023082F03AtanP2 q11EdgeS004G023082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4928146eecaaf1fc : q11EdgeS004G023082F03AtanP3 = N3.frac (1877862033505826651241580674648825008187563128571972912400710047201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanP3_exact : (q11EdgeS004G023082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G023082F03AtanP3 = N3.frac (1877862033505826651241580674648825008187563128571972912400710047201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4928146eecaaf1fc
  have hBridge2 : q11EdgeS004G023082F03AtanP2 = N3.frac (152209743581699732540555725530438593235604801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d09cf81f66f9992
  have hBridge3 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge10 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152209743581699732540555725530438593235604801 : Int) * (12337331299016806922401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1877862033505826651241580674648825008187563128571972912400710047201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F03AtanP2 * (q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (1877862033505826651241580674648825008187563128571972912400710047201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1877862033505826651241580674648825008187563128571972912400710047201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1877862033505826651241580674648825008187563128571972912400710047201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F03AtanP2 * (q11EdgeS004G023082F03AtanDown ^ 2)) = q11EdgeS004G023082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03AtanDown ^ 2) 2 q11EdgeS004G023082F03AtanP2 q11EdgeS004G023082F03AtanP3 q11EdgeS004G023082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9c4ebb02be2f1dbc : q11EdgeS004G023082F03AtanP4 = N3.frac (23167806041206782924708026958087259543789757878507799149496663229838857348479608254249601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanP4_exact : (q11EdgeS004G023082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G023082F03AtanP4 = N3.frac (23167806041206782924708026958087259543789757878507799149496663229838857348479608254249601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c4ebb02be2f1dbc
  have hBridge2 : q11EdgeS004G023082F03AtanP3 = N3.frac (1877862033505826651241580674648825008187563128571972912400710047201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4928146eecaaf1fc
  have hBridge3 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge10 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1877862033505826651241580674648825008187563128571972912400710047201 : Int) * (12337331299016806922401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23167806041206782924708026958087259543789757878507799149496663229838857348479608254249601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F03AtanP3 * (q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (23167806041206782924708026958087259543789757878507799149496663229838857348479608254249601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23167806041206782924708026958087259543789757878507799149496663229838857348479608254249601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23167806041206782924708026958087259543789757878507799149496663229838857348479608254249601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F03AtanP3 * (q11EdgeS004G023082F03AtanDown ^ 2)) = q11EdgeS004G023082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03AtanDown ^ 2) 3 q11EdgeS004G023082F03AtanP3 q11EdgeS004G023082F03AtanP4 q11EdgeS004G023082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4ecf3ebcd28925f0 : q11EdgeS004G023082F03AtanP5 = N3.frac (285828898601731106226435082835556127977400229600685330984813422327532249708905952681602757566821751122492212001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanP5_exact : (q11EdgeS004G023082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G023082F03AtanP5 = N3.frac (285828898601731106226435082835556127977400229600685330984813422327532249708905952681602757566821751122492212001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ecf3ebcd28925f0
  have hBridge2 : q11EdgeS004G023082F03AtanP4 = N3.frac (23167806041206782924708026958087259543789757878507799149496663229838857348479608254249601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c4ebb02be2f1dbc
  have hBridge3 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge10 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23167806041206782924708026958087259543789757878507799149496663229838857348479608254249601 : Int) * (12337331299016806922401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (285828898601731106226435082835556127977400229600685330984813422327532249708905952681602757566821751122492212001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F03AtanP4 * (q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (285828898601731106226435082835556127977400229600685330984813422327532249708905952681602757566821751122492212001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (285828898601731106226435082835556127977400229600685330984813422327532249708905952681602757566821751122492212001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (285828898601731106226435082835556127977400229600685330984813422327532249708905952681602757566821751122492212001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F03AtanP4 * (q11EdgeS004G023082F03AtanDown ^ 2)) = q11EdgeS004G023082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03AtanDown ^ 2) 4 q11EdgeS004G023082F03AtanP4 q11EdgeS004G023082F03AtanP5 q11EdgeS004G023082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_71e34fea1383b2ff : q11EdgeS004G023082F03AtanP6 = N3.frac (3526365816882638416548053920765379870138910616188917596549731430531049813864091124392833219599185749484244738746995380551827647934401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanP6_exact : (q11EdgeS004G023082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G023082F03AtanP6 = N3.frac (3526365816882638416548053920765379870138910616188917596549731430531049813864091124392833219599185749484244738746995380551827647934401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_71e34fea1383b2ff
  have hBridge2 : q11EdgeS004G023082F03AtanP5 = N3.frac (285828898601731106226435082835556127977400229600685330984813422327532249708905952681602757566821751122492212001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ecf3ebcd28925f0
  have hBridge3 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111073540049 : Int) * (-111073540049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12337331299016806922401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F03AtanDown ^ 2) = (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanDown) := pow_two q11EdgeS004G023082F03AtanDown
  have hBridge10 : (q11EdgeS004G023082F03AtanDown ^ 2) = N3.frac (12337331299016806922401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (285828898601731106226435082835556127977400229600685330984813422327532249708905952681602757566821751122492212001 : Int) * (12337331299016806922401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3526365816882638416548053920765379870138910616188917596549731430531049813864091124392833219599185749484244738746995380551827647934401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F03AtanP5 * (q11EdgeS004G023082F03AtanDown ^ 2)) = N3.frac (3526365816882638416548053920765379870138910616188917596549731430531049813864091124392833219599185749484244738746995380551827647934401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3526365816882638416548053920765379870138910616188917596549731430531049813864091124392833219599185749484244738746995380551827647934401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3526365816882638416548053920765379870138910616188917596549731430531049813864091124392833219599185749484244738746995380551827647934401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F03AtanP5 * (q11EdgeS004G023082F03AtanDown ^ 2)) = q11EdgeS004G023082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F03AtanDown ^ 2) 5 q11EdgeS004G023082F03AtanP5 q11EdgeS004G023082F03AtanP6 q11EdgeS004G023082F03AtanP5_exact hBridge19
def q11EdgeS004G023082F03AtanSeries : QI := ⟨((-15566259351514178551579564780461713587001191270841430383666497422097242755275192376144773855427568810371610087507938170464972784037089273550106467630116184077721 : Rat) / (45045 * 2 ^ 520)), ((-15566259351370845004602493567713371412839455160485376471467036793932368461020261363733368460521078368645234798220436986962758760409746439417500125788617946352231 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G023082F03AtanShifted : QI := ⟨((2127693271806731909574510629695300800368966358318715922477416795784124736060775655019137165436967438440906341692003311774663033089203327063562853380716495836444734735883753399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2127693271820401261847144756677887230801581240964387315840545681173436477548384051447285262246606211271319777465957360306306551153127362077037174916870811207579244500018473033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G023082F03AtanPositive : QI := ⟨((21033679706640095668125823871187511226127851572967539242047236645499180676636317601161320685453281140215357048531895734103922664306604733330066597061744132935905675232127539127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21033679706653765020472182938136438511827838520560010237316164851370497344845063427427413955692444195708128934960259959014997027713791740042846014258453152072083776758893979721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G023082F03AtanValue : QI := ⟨((1568449931795 : Rat) / 1099511627776), ((1568449931797 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2f30b66aeeaaa78d : q11EdgeS004G023082F03AtanSeries.lo = N3.frac (-15566259351514178551579564780461713587001191270841430383666497422097242755275192376144773855427568810371610087507938170464972784037089273550106467630116184077721) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c2143cc18551294 : q11EdgeS004G023082F03AtanSeries.hi = N3.frac (-15566259351370845004602493567713371412839455160485376471467036793932368461020261363733368460521078368645234798220436986962758760409746439417500125788617946352231) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanSeries_exact : atser q11EdgeS004G023082F03AtanRatio = q11EdgeS004G023082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082F03AtanRatio q11EdgeS004G023082F03AtanDown q11EdgeS004G023082F03AtanUp q11EdgeS004G023082F03AtanH0 q11EdgeS004G023082F03AtanP6 q11EdgeS004G023082F03AtanSeries
    q11EdgeS004G023082F03AtanDown_exact q11EdgeS004G023082F03AtanUp_exact q11EdgeS004G023082F03AtanH0_exact q11EdgeS004G023082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F03AtanDown = N3.frac (-111073540049) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082F03AtanUp = N3.frac (-6942096253) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G023082F03AtanH0 = N3.frac (8917243850587212885505528090663540737330742134801517330993790628441574554543458772314471441156391441243377617804710719678053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6b017b753ed5976
  have hBridge7 : q11EdgeS004G023082F03AtanP6 = N3.frac (3526365816882638416548053920765379870138910616188917596549731430531049813864091124392833219599185749484244738746995380551827647934401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_71e34fea1383b2ff
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-111073540049 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111073540048 rfl
  have hBridge11 : q11EdgeS004G023082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-111073540049 : Int) * (8917243850587212885505528090663540737330742134801517330993790628441574554543458772314471441156391441243377617804710719678053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-990469841964897762605487125989211295072049175868768091930106392338526109740702202857651816041551191621267134187261751583019832281844597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanH0) = N3.frac (-990469841964897762605487125989211295072049175868768091930106392338526109740702202857651816041551191621267134187261751583019832281844597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G023082F03AtanDown) = N3.frac (111073540049) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-111073540049) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (111073540049 : Int) * (3526365816882638416548053920765379870138910616188917596549731430531049813864091124392833219599185749484244738746995380551827647934401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (391685934788938338493236211501144893738572707520491006410327418269284622838247120948232801425727770073128339083731933480141423972987161598325649 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G023082F03AtanDown) * q11EdgeS004G023082F03AtanP6) = N3.frac (391685934788938338493236211501144893738572707520491006410327418269284622838247120948232801425727770073128339083731933480141423972987161598325649) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (391685934788938338493236211501144893738572707520491006410327418269284622838247120948232801425727770073128339083731933480141423972987161598325649 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (391685934788938338493236211501144893738572707520491006410327418269284622838247120948232801425727770073128339083731933480141423972987161598325649 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G023082F03AtanDown) * q11EdgeS004G023082F03AtanP6) / (13 : Rat)) = N3.frac (391685934788938338493236211501144893738572707520491006410327418269284622838247120948232801425727770073128339083731933480141423972987161598325649) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-990469841964897762605487125989211295072049175868768091930106392338526109740702202857651816041551191621267134187261751583019832281844597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (391685934788938338493236211501144893738572707520491006410327418269284622838247120948232801425727770073128339083731933480141423972987161598325649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15566259351514178551579564780461713587001191270841430383666497422097242755275192376144773855427568810371610087507938170464972784037089273550106467630116184077721 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanH0) - (((-q11EdgeS004G023082F03AtanDown) * q11EdgeS004G023082F03AtanP6) / (13 : Rat))) = N3.frac (-15566259351514178551579564780461713587001191270841430383666497422097242755275192376144773855427568810371610087507938170464972784037089273550106467630116184077721) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-990469841964897762605487125989211295072049175868768091930106392338526109740702202857651816041551191621267134187261751583019832281844597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (391685934788938338493236211501144893738572707520491006410327418269284622838247120948232801425727770073128339083731933480141423972987161598325649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15566259351511464168051477437775955460055488336727822074803380419422819186266586233708504802879397557057729794061331391075122521738071893481973666600239787330151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanH0) + (((-q11EdgeS004G023082F03AtanDown) * q11EdgeS004G023082F03AtanP6) / (13 : Rat))) = N3.frac (-15566259351511464168051477437775955460055488336727822074803380419422819186266586233708504802879397557057729794061331391075122521738071893481973666600239787330151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-6942096253 : Int) * 1099511627776 - (-111073540049 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G023082F03AtanUp - q11EdgeS004G023082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-15566259351511464168051477437775955460055488336727822074803380419422819186266586233708504802879397557057729794061331391075122521738071893481973666600239787330151 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15566259351370845004602493567713371412839455160485376471467036793932368461020261363733368460521078368645234798220436986962758760409746439417500125788617946352231 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanH0) + (((-q11EdgeS004G023082F03AtanDown) * q11EdgeS004G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G023082F03AtanUp - q11EdgeS004G023082F03AtanDown)) = N3.frac (-15566259351370845004602493567713371412839455160485376471467036793932368461020261363733368460521078368645234798220436986962758760409746439417500125788617946352231) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G023082F03AtanSeries.lo = N3.frac (-15566259351514178551579564780461713587001191270841430383666497422097242755275192376144773855427568810371610087507938170464972784037089273550106467630116184077721) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f30b66aeeaaa78d
  have hBridge53 : q11EdgeS004G023082F03AtanSeries.hi = N3.frac (-15566259351370845004602493567713371412839455160485376471467036793932368461020261363733368460521078368645234798220436986962758760409746439417500125788617946352231) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2143cc18551294
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-15566259351514178551579564780461713587001191270841430383666497422097242755275192376144773855427568810371610087507938170464972784037089273550106467630116184077721 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15566259351514178551579564780461713587001191270841430383666497422097242755275192376144773855427568810371610087507938170464972784037089273550106467630116184077721 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanH0) - (((-q11EdgeS004G023082F03AtanDown) * q11EdgeS004G023082F03AtanP6) / (13 : Rat))) = q11EdgeS004G023082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-15566259351370845004602493567713371412839455160485376471467036793932368461020261363733368460521078368645234798220436986962758760409746439417500125788617946352231 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15566259351370845004602493567713371412839455160485376471467036793932368461020261363733368460521078368645234798220436986962758760409746439417500125788617946352231 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G023082F03AtanDown * q11EdgeS004G023082F03AtanH0) + (((-q11EdgeS004G023082F03AtanDown) * q11EdgeS004G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G023082F03AtanUp - q11EdgeS004G023082F03AtanDown)) = q11EdgeS004G023082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_052bba8306c77b10 : q11EdgeS004G023082F03AtanShifted.lo = N3.frac (2127693271806731909574510629695300800368966358318715922477416795784124736060775655019137165436967438440906341692003311774663033089203327063562853380716495836444734735883753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b23ae545ac116c0d : q11EdgeS004G023082F03AtanShifted.hi = N3.frac (2127693271820401261847144756677887230801581240964387315840545681173436477548384051447285262246606211271319777465957360306306551153127362077037174916870811207579244500018473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanShifted_exact : atanS q11EdgeS004G023082F03AtanReduced = q11EdgeS004G023082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082F03AtanReduced q11EdgeS004G023082F03AtanRatio q11EdgeS004G023082F03AtanIndex q11EdgeS004G023082F03AtanSeries q11EdgeS004G023082F03AtanShifted
    q11EdgeS004G023082F03AtanIndex_exact q11EdgeS004G023082F03AtanRatio_exact q11EdgeS004G023082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082F03AtanSeries.lo = N3.frac (-15566259351514178551579564780461713587001191270841430383666497422097242755275192376144773855427568810371610087507938170464972784037089273550106467630116184077721) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f30b66aeeaaa78d
  have hBridge9 : q11EdgeS004G023082F03AtanSeries.hi = N3.frac (-15566259351370845004602493567713371412839455160485376471467036793932368461020261363733368460521078368645234798220436986962758760409746439417500125788617946352231) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2143cc18551294
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15566259351514178551579564780461713587001191270841430383666497422097242755275192376144773855427568810371610087507938170464972784037089273550106467630116184077721 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2127693271806731909574510629695300800368966358318715922477416795784124736060775655019137165436967438440906341692003311774663033089203327063562853380716495836444734735883753399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G023082F03AtanSeries.lo) = N3.frac (2127693271806731909574510629695300800368966358318715922477416795784124736060775655019137165436967438440906341692003311774663033089203327063562853380716495836444734735883753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15566259351370845004602493567713371412839455160485376471467036793932368461020261363733368460521078368645234798220436986962758760409746439417500125788617946352231 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2127693271820401261847144756677887230801581240964387315840545681173436477548384051447285262246606211271319777465957360306306551153127362077037174916870811207579244500018473033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G023082F03AtanSeries.hi) = N3.frac (2127693271820401261847144756677887230801581240964387315840545681173436477548384051447285262246606211271319777465957360306306551153127362077037174916870811207579244500018473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082F03AtanShifted.lo = N3.frac (2127693271806731909574510629695300800368966358318715922477416795784124736060775655019137165436967438440906341692003311774663033089203327063562853380716495836444734735883753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_052bba8306c77b10
  have hBridge21 : q11EdgeS004G023082F03AtanShifted.hi = N3.frac (2127693271820401261847144756677887230801581240964387315840545681173436477548384051447285262246606211271319777465957360306306551153127362077037174916870811207579244500018473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b23ae545ac116c0d
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2127693271806731909574510629695300800368966358318715922477416795784124736060775655019137165436967438440906341692003311774663033089203327063562853380716495836444734735883753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2127693271806731909574510629695300800368966358318715922477416795784124736060775655019137165436967438440906341692003311774663033089203327063562853380716495836444734735883753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G023082F03AtanSeries.lo) = q11EdgeS004G023082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2127693271820401261847144756677887230801581240964387315840545681173436477548384051447285262246606211271319777465957360306306551153127362077037174916870811207579244500018473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2127693271820401261847144756677887230801581240964387315840545681173436477548384051447285262246606211271319777465957360306306551153127362077037174916870811207579244500018473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G023082F03AtanSeries.hi) = q11EdgeS004G023082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_11003d4b67a8ad3e : q11EdgeS004G023082F03AtanPositive.lo = N3.frac (21033679706640095668125823871187511226127851572967539242047236645499180676636317601161320685453281140215357048531895734103922664306604733330066597061744132935905675232127539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0c7e75d6ec6cacb : q11EdgeS004G023082F03AtanPositive.hi = N3.frac (21033679706653765020472182938136438511827838520560010237316164851370497344845063427427413955692444195708128934960259959014997027713791740042846014258453152072083776758893979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F03AtanPositive_exact : atanP q11EdgeS004G023082F03AtanMagnitude = q11EdgeS004G023082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082F03AtanMagnitude q11EdgeS004G023082F03AtanReduced q11EdgeS004G023082F03AtanShifted q11EdgeS004G023082F03AtanPositive
    q11EdgeS004G023082F03AtanReduced_exact q11EdgeS004G023082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F03AtanMagnitude = N3.frac (2022255025863789201501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (1 : Int) * 293852636837500000000 < (2022255025863789201501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1728402389026289201500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082F03AtanShifted.lo = N3.frac (2127693271806731909574510629695300800368966358318715922477416795784124736060775655019137165436967438440906341692003311774663033089203327063562853380716495836444734735883753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_052bba8306c77b10
  have hBridge24 : q11EdgeS004G023082F03AtanShifted.hi = N3.frac (2127693271820401261847144756677887230801581240964387315840545681173436477548384051447285262246606211271319777465957360306306551153127362077037174916870811207579244500018473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b23ae545ac116c0d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2127693271820401261847144756677887230801581240964387315840545681173436477548384051447285262246606211271319777465957360306306551153127362077037174916870811207579244500018473033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21033679706640095668125823871187511226127851572967539242047236645499180676636317601161320685453281140215357048531895734103922664306604733330066597061744132935905675232127539127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082F03AtanShifted.hi) = N3.frac (21033679706640095668125823871187511226127851572967539242047236645499180676636317601161320685453281140215357048531895734103922664306604733330066597061744132935905675232127539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2127693271806731909574510629695300800368966358318715922477416795784124736060775655019137165436967438440906341692003311774663033089203327063562853380716495836444734735883753399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21033679706653765020472182938136438511827838520560010237316164851370497344845063427427413955692444195708128934960259959014997027713791740042846014258453152072083776758893979721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082F03AtanShifted.lo) = N3.frac (21033679706653765020472182938136438511827838520560010237316164851370497344845063427427413955692444195708128934960259959014997027713791740042846014258453152072083776758893979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082F03AtanPositive.lo = N3.frac (21033679706640095668125823871187511226127851572967539242047236645499180676636317601161320685453281140215357048531895734103922664306604733330066597061744132935905675232127539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11003d4b67a8ad3e
  have hBridge46 : q11EdgeS004G023082F03AtanPositive.hi = N3.frac (21033679706653765020472182938136438511827838520560010237316164851370497344845063427427413955692444195708128934960259959014997027713791740042846014258453152072083776758893979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0c7e75d6ec6cacb
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21033679706640095668125823871187511226127851572967539242047236645499180676636317601161320685453281140215357048531895734103922664306604733330066597061744132935905675232127539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21033679706640095668125823871187511226127851572967539242047236645499180676636317601161320685453281140215357048531895734103922664306604733330066597061744132935905675232127539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082F03AtanShifted.hi) = q11EdgeS004G023082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21033679706653765020472182938136438511827838520560010237316164851370497344845063427427413955692444195708128934960259959014997027713791740042846014258453152072083776758893979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21033679706653765020472182938136438511827838520560010237316164851370497344845063427427413955692444195708128934960259959014997027713791740042846014258453152072083776758893979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082F03AtanShifted.lo) = q11EdgeS004G023082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082F03AtanValue_exact : atanI q11EdgeS004G023082F03AtanArgument = q11EdgeS004G023082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082F03AtanArgument q11EdgeS004G023082F03AtanMagnitude q11EdgeS004G023082F03AtanPositive q11EdgeS004G023082F03AtanValue
    q11EdgeS004G023082F03AtanMagnitude_exact q11EdgeS004G023082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F03AtanArgument = N3.frac (2022255025863789201501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (0 : Int) * 293852636837500000000 ≤ (2022255025863789201501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2022255025863789201501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082F03AtanPositive.lo = N3.frac (21033679706640095668125823871187511226127851572967539242047236645499180676636317601161320685453281140215357048531895734103922664306604733330066597061744132935905675232127539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11003d4b67a8ad3e
  have hBridge10 : q11EdgeS004G023082F03AtanPositive.hi = N3.frac (21033679706653765020472182938136438511827838520560010237316164851370497344845063427427413955692444195708128934960259959014997027713791740042846014258453152072083776758893979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0c7e75d6ec6cacb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1568449931795 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21033679706640095668125823871187511226127851572967539242047236645499180676636317601161320685453281140215357048531895734103922664306604733330066597061744132935905675232127539127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7312935883054532851229031825288459491666342708119463946140976145361181796920666282374379223902639712339444754895977839978666261757684157534076498880998211272957197164899991552 rfl
  have hInt13 : (21033679706640095668125823871187511226127851572967539242047236645499180676636317601161320685453281140215357048531895734103922664306604733330066597061744132935905675232127539127 : Int) * 1099511627776 < ((1568449931795 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7432052110213638202245381164071460889493521388281521398086509822227852888984190250097310906979395563546724313756616499882352870353256595474641853645345980727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G023082F03AtanPositive.lo) = N3.frac (1568449931795) 1099511627776 := root129_rdn_cert (1568449931795 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1568449931797 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21033679706653765020472182938136438511827838520560010237316164851370497344845063427427413955692444195708128934960259959014997027713791740042846014258453152072083776758893979721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7597559738775304445746220592982595439857866901924525114364120428331180708294117426803917061760039085554227435223325658936802377651879307707498566994171840413317128443444330495 rfl
  have hInt17 : (21033679706653765020472182938136438511827838520560010237316164851370497344845063427427413955692444195708128934960259959014997027713791740042846014258453152072083776758893979721 : Int) * 1099511627776 ≤ (1568449931797 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7147428254492866607728192396377324941301997194476460229863365539257853977610739105667773069121996190331941633429268680924216754459061445301219785532172351586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G023082F03AtanPositive.hi) = N3.frac (1568449931797) 1099511627776 := root129_rup_cert (1568449931797 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082F03AtanValue.lo = N3.frac (1568449931795) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G023082F03AtanValue.hi = N3.frac (1568449931797) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1568449931795 : Int) * 1099511627776 = (1568449931795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082F03AtanPositive.lo) = q11EdgeS004G023082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1568449931797 : Int) * 1099511627776 = (1568449931797 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082F03AtanPositive.hi) = q11EdgeS004G023082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082F03 : EV := ⟨⟨((5657977714669 : Rat) / 1099511627776), ((2828988857339 : Rat) / 549755813888)⟩, ⟨((1893353441469 : Rat) / 1099511627776), ((946676720735 : Rat) / 549755813888)⟩, ⟨((1568449931795 : Rat) / 1099511627776), ((1568449931797 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G023082F03AtU_exact : edge q11EdgeS004G023082F03U q11EdgeS004G023082Y = q11EdgeS004G023082F03 := by
  refine q11Edge082_exact q11EdgeS004G023082F03U q11EdgeS004G023082Y q11EdgeS004G023082F03LogArgument q11EdgeS004G023082F03AtanArgument q11EdgeS004G023082F03LogValue q11EdgeS004G023082F03AtanValue q11EdgeS004G023082F03
    q11EdgeS004G023082F03LogArgument_exact q11EdgeS004G023082F03AtanArgument_exact q11EdgeS004G023082F03LogValue_exact q11EdgeS004G023082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F03U = N3.frac (2022255025863789201501) (365191213166096245000) := rfl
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
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (2022255025863789201501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2022255025863789201501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082F03LogValue.lo = N3.frac (1893353441469) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G023082F03LogValue.hi = N3.frac (946676720735) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1893353441469 : Int) * (1099511627776 : Int) = (1893353441469 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.lo) = N3.frac (1893353441469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (946676720735 : Int) * (549755813888 : Int) = (946676720735 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.hi) = N3.frac (946676720735) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082F03AtanValue.lo = N3.frac (1568449931795) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G023082F03AtanValue.hi = N3.frac (1568449931797) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1893353441469 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (793841813693 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.lo) - (1 : Rat)) = N3.frac (793841813693) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2022255025863789201501 : Int) * (793841813693 : Int) * (401531985237746684995431301120000 : Int) = (1605350597481495043692982077953193 : Int) * 365191213166096245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.lo) - (1 : Rat))) = N3.frac (1605350597481495043692982077953193) (401531985237746684995431301120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (1568449931795 : Int) * (2509574907735916781221445632 : Int) = (2880582176284736121864453125 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082F03AtanValue.lo) = N3.frac (2880582176284736121864453125) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1605350597481495043692982077953193 : Int) * 2509574907735916781221445632 + (2880582176284736121864453125 : Int) * 401531985237746684995431301120000) * (401531985237746684995431301120000 : Int) = (2066243745687052823191294577953193 : Int) * 401531985237746684995431301120000 * 2509574907735916781221445632 := rfl
  have hBridge57 : ((q11EdgeS004G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F03AtanValue.lo)) = N3.frac (2066243745687052823191294577953193) (401531985237746684995431301120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((946676720735 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (396920906847 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.hi) - (1 : Rat)) = N3.frac (396920906847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2022255025863789201501 : Int) * (396920906847 : Int) * (200765992618873342497715650560000 : Int) = (802675298741758649359422933577347 : Int) * 365191213166096245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.hi) - (1 : Rat))) = N3.frac (802675298741758649359422933577347) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (1568449931797 : Int) * (2509574907735916781221445632 : Int) = (2880582176288409279824921875 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082F03AtanValue.hi) = N3.frac (2880582176288409279824921875) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((802675298741758649359422933577347 : Int) * 2509574907735916781221445632 + (2880582176288409279824921875 : Int) * 200765992618873342497715650560000) * (200765992618873342497715650560000 : Int) = (1033121872844831391745416683577347 : Int) * 200765992618873342497715650560000 * 2509574907735916781221445632 := rfl
  have hBridge77 : ((q11EdgeS004G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F03AtanValue.hi)) = N3.frac (1033121872844831391745416683577347) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (401531985237746684995431301120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5657977714669 : Int) * 401531985237746684995431301120000 ≤ (2066243745687052823191294577953193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378195709575598621111377637408768 rfl
  have hInt80 : (2066243745687052823191294577953193 : Int) * 1099511627776 < ((5657977714669 : Int)+1) * 401531985237746684995431301120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23336275662148063884053663711231 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F03AtanValue.lo))) = N3.frac (5657977714669) 1099511627776 := root129_rdn_cert (5657977714669 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (200765992618873342497715650560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5657977714678 : Int)-1) * 200765992618873342497715650560000 < (1033121872844831391745416683577347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17810762525127899071211500470271 rfl
  have hInt84 : (1033121872844831391745416683577347 : Int) * 1099511627776 ≤ (5657977714678 : Int) * 200765992618873342497715650560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182955230093745443426504150089728 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F03AtanValue.hi))) = N3.frac (5657977714678) 1099511627776 := root129_rup_cert (5657977714678 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082F03.g.lo = N3.frac (5657977714669) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5657977714669 : Int) * 1099511627776 = (5657977714669 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F03AtanValue.lo))) = q11EdgeS004G023082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082F03.g.hi = N3.frac (2828988857339) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5657977714678 : Int) * 549755813888 = (2828988857339 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F03AtanValue.hi))) = q11EdgeS004G023082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082F03.l.lo = N3.frac (1893353441469) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1893353441469 : Int) * 1099511627776 = (1893353441469 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.lo) = q11EdgeS004G023082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082F03.l.hi = N3.frac (946676720735) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (946676720735 : Int) * 549755813888 = (946676720735 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F03LogValue.hi) = q11EdgeS004G023082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082F03.a.lo = N3.frac (1568449931795) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1568449931795 : Int) * 1099511627776 = (1568449931795 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G023082F03AtanValue.lo = q11EdgeS004G023082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082F03.a.hi = N3.frac (1568449931797) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1568449931797 : Int) * 1099511627776 = (1568449931797 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G023082F03AtanValue.hi = q11EdgeS004G023082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082F03_exact : edge (q11EdgeS004G023082X + frequencyEdge 3) q11EdgeS004G023082Y = q11EdgeS004G023082F03 := by
  rw [q11EdgeS004G023082F03U_exact]
  exact q11EdgeS004G023082F03AtU_exact

end Li2Lean.P0.Q11Data
end
