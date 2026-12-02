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
def q11EdgeS004G023082F00U : Rat := ((926681386365500466501 : Rat) / 365191213166096245000)
def q11EdgeS004G023082F00LogArgument : Rat := ((945087764012637615896583341784448623183001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082F00AtanArgument : Rat := ((926681386365500466501 : Rat) / 293852636837500000000)
theorem q11EdgeS004G023082F00U_exact : q11EdgeS004G023082X + frequencyEdge 0 = q11EdgeS004G023082F00U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 2 + (1 : Int) * 365191213166096245000) * (365191213166096245000 : Int) = (926681386365500466501 : Int) * 365191213166096245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G023082X + frequencyEdge 0) = N3.frac (926681386365500466501) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082F00U = N3.frac (926681386365500466501) (365191213166096245000) := rfl
  have hInt9 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (926681386365500466501 : Int) * 365191213166096245000 = (926681386365500466501 : Int) * 365191213166096245000 := rfl
  have hBridge12 : (q11EdgeS004G023082X + frequencyEdge 0) = q11EdgeS004G023082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082F00LogArgument_exact : q11EdgeS004G023082F00U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082F00LogArgument := by
  have hBridge1 : q11EdgeS004G023082F00U = N3.frac (926681386365500466501) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926681386365500466501 : Int) * (926681386365500466501 : Int) * (133364622173725147400178332603100025000000 : Int) = (858738391836285953895177091784448623183001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082F00U * q11EdgeS004G023082F00U) = N3.frac (858738391836285953895177091784448623183001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00U ^ 2) = (q11EdgeS004G023082F00U * q11EdgeS004G023082F00U) := pow_two q11EdgeS004G023082F00U
  have hBridge8 : (q11EdgeS004G023082F00U ^ 2) = N3.frac (858738391836285953895177091784448623183001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((858738391836285953895177091784448623183001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (945087764012637615896583341784448623183001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082F00U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (945087764012637615896583341784448623183001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082F00LogArgument = N3.frac (945087764012637615896583341784448623183001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (945087764012637615896583341784448623183001 : Int) * 133364622173725147400178332603100025000000 = (945087764012637615896583341784448623183001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082F00U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082F00AtanArgument_exact : q11EdgeS004G023082F00U / q11EdgeS004G023082Y = q11EdgeS004G023082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G023082F00U = N3.frac (926681386365500466501) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (926681386365500466501 : Int) * 73038242633219249 * (293852636837500000000 : Int) = (926681386365500466501 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082F00U / q11EdgeS004G023082Y) = N3.frac (926681386365500466501) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082F00AtanArgument = N3.frac (926681386365500466501) (293852636837500000000) := rfl
  have hInt10 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926681386365500466501 : Int) * 293852636837500000000 = (926681386365500466501 : Int) * 293852636837500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082F00U / q11EdgeS004G023082Y) = q11EdgeS004G023082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082F00LogK : Int := 3
def q11EdgeS004G023082F00LogDown : Rat := ((973960493479 : Rat) / 1099511627776)
def q11EdgeS004G023082F00LogUp : Rat := ((121745061685 : Rat) / 137438953472)
def q11EdgeS004G023082F00LogY : Rat := ((-125551134297 : Rat) / 2073472121255)
theorem q11EdgeS004G023082F00LogK_exact : logRed q11EdgeS004G023082F00LogArgument = q11EdgeS004G023082F00LogK := by
  have hBridge1 : q11EdgeS004G023082F00LogArgument = N3.frac (945087764012637615896583341784448623183001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (45219722753775742272621500652656440817001 : Int) * 945087764012637615896583341784448623183001 + (-320449351335222901272731896889599667178623 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082F00LogArgument.num = (945087764012637615896583341784448623183001 : Int) ∧ q11EdgeS004G023082F00LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (45219722753775742272621500652656440817001) (-320449351335222901272731896889599667178623) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 945087764012637615896583341784448623183001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (945087764012637615896583341784448623183001 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 945087764012637615896583341784448623183001 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 133364622173725147400178332603100025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (133364622173725147400178332603100025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 133364622173725147400178332603100025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1066916977389801179201426660824800200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (945087764012637615896583341784448623183001 : Int) * 1 * (1066916977389801179201426660824800200000000 : Int) = (945087764012637615896583341784448623183001 : Int) * 133364622173725147400178332603100025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082F00LogArgument / pow2z (3 : Int)) = N3.frac (945087764012637615896583341784448623183001) (1066916977389801179201426660824800200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1066916977389801179201426660824800200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066916977389801179201426660824800199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (945087764012637615896583341784448623183001 : Int) * 3 ≤ (4 : Int) * 1066916977389801179201426660824800200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1432404617521291869115956617945854930450997 rfl
  have hBridge42 : (q11EdgeS004G023082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1066916977389801179201426660824800200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066916977389801179201426660824800199999999 rfl
  have hInt45 : (2 : Int) * 1066916977389801179201426660824800200000000 ≤ (945087764012637615896583341784448623183001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 701429337258310489286896703703745469549003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G023082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 945087764012637615896583341784448623183001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G023082F00LogDown_exact : rdn (q11EdgeS004G023082F00LogArgument / pow2z q11EdgeS004G023082F00LogK) = q11EdgeS004G023082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G023082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F00LogArgument = N3.frac (945087764012637615896583341784448623183001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066916977389801179201426660824800200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (945087764012637615896583341784448623183001 : Int) * 1 * (1066916977389801179201426660824800200000000 : Int) = (945087764012637615896583341784448623183001 : Int) * 133364622173725147400178332603100025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F00LogArgument / pow2z q11EdgeS004G023082F00LogK) = N3.frac (945087764012637615896583341784448623183001) (1066916977389801179201426660824800200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1066916977389801179201426660824800200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (973960493479 : Int) * 1066916977389801179201426660824800200000000 ≤ (945087764012637615896583341784448623183001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1021496652942582084515302245005584042635776 rfl
  have hInt18 : (945087764012637615896583341784448623183001 : Int) * 1099511627776 < ((973960493479 : Int)+1) * 1066916977389801179201426660824800200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45420324447219094686124415819216157364223 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082F00LogArgument / pow2z q11EdgeS004G023082F00LogK)) = N3.frac (973960493479) 1099511627776 := root129_rdn_cert (973960493479 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082F00LogDown = N3.frac (973960493479) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (973960493479 : Int) * 1099511627776 = (973960493479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082F00LogArgument / pow2z q11EdgeS004G023082F00LogK)) = q11EdgeS004G023082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082F00LogUp_exact : rup (q11EdgeS004G023082F00LogArgument / pow2z q11EdgeS004G023082F00LogK) = q11EdgeS004G023082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G023082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F00LogArgument = N3.frac (945087764012637615896583341784448623183001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066916977389801179201426660824800200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (945087764012637615896583341784448623183001 : Int) * 1 * (1066916977389801179201426660824800200000000 : Int) = (945087764012637615896583341784448623183001 : Int) * 133364622173725147400178332603100025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F00LogArgument / pow2z q11EdgeS004G023082F00LogK) = N3.frac (945087764012637615896583341784448623183001) (1066916977389801179201426660824800200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1066916977389801179201426660824800200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((973960493480 : Int)-1) * 1066916977389801179201426660824800200000000 < (945087764012637615896583341784448623183001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021496652942582084515302245005584042635775 rfl
  have hInt18 : (945087764012637615896583341784448623183001 : Int) * 1099511627776 ≤ (973960493480 : Int) * 1066916977389801179201426660824800200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45420324447219094686124415819216157364224 rfl
  have hBridge19 : (rup (q11EdgeS004G023082F00LogArgument / pow2z q11EdgeS004G023082F00LogK)) = N3.frac (973960493480) 1099511627776 := root129_rup_cert (973960493480 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082F00LogUp = N3.frac (121745061685) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (973960493480 : Int) * 137438953472 = (121745061685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082F00LogArgument / pow2z q11EdgeS004G023082F00LogK)) = q11EdgeS004G023082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082F00LogY_exact : logCoordinate q11EdgeS004G023082F00LogDown = q11EdgeS004G023082F00LogY := by
  have hBridge1 : q11EdgeS004G023082F00LogDown = N3.frac (973960493479) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((973960493479 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-125551134297 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082F00LogDown - (1 : Rat)) = N3.frac (-125551134297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((973960493479 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2073472121255 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082F00LogDown + (1 : Rat)) = N3.frac (2073472121255) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-125551134297 : Int) * 1099511627776 * (2073472121255 : Int) = (-125551134297 : Int) * 1099511627776 * (2073472121255 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082F00LogDown - (1 : Rat)) / (q11EdgeS004G023082F00LogDown + (1 : Rat))) = N3.frac (-125551134297) (2073472121255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082F00LogDown = ((q11EdgeS004G023082F00LogDown - (1 : Rat)) / (q11EdgeS004G023082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082F00LogDown = N3.frac (-125551134297) (2073472121255) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt23 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-125551134297 : Int) * 2073472121255 = (-125551134297 : Int) * 2073472121255 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082F00LogDown = q11EdgeS004G023082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082F00LogH0 : Rat := ((113241169751857847076609620527879876881360714509037056207866279672897384436746793528952032576466012581304228724336136750088668 : Rat) / 113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125)
def q11EdgeS004G023082F00LogH1 : Rat := ((26365327641359055804212795538792591977695947764558988844588015468856615418523932739951018070881022381 : Rat) / 78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375)
def q11EdgeS004G023082F00LogH2 : Rat := ((1227012677516751473450683577353979922621273924890694816545238031892764604128 : Rat) / 6118992599191863871998917164403462071637013398830904933380380090897516828125)
def q11EdgeS004G023082F00LogH3 : Rat := ((203904071103838359181018998413664363936997611188567 : Rat) / 1423257650617308952311544100425781067611225808798125)
def q11EdgeS004G023082F00LogH4 : Rat := ((47434020799748173617683156 : Rat) / 425629377124549232854727475)
def q11EdgeS004G023082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082F00LogP1 : Rat := ((15763087323263329684209 : Rat) / 4299286637621709422775025)
def q11EdgeS004G023082F00LogP2 : Rat := ((248474921960825083942918304887599611663955681 : Rat) / 18483865592432583796253819486049104774171763750625)
def q11EdgeS004G023082F00LogP3 : Rat := ((3916731892509527006054826375822144972327759918184432445505501541329 : Rat) / 79467436353141089246739183953291715216065109075726038095849092089578140625)
def q11EdgeS004G023082F00LogP4 : Rat := ((61739786843438115578254830566716461776453467555632630320597533945374977794517328332173761 : Rat) / 341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625)
def q11EdgeS004G023082F00LogP5 : Rat := ((973209651332779463979211066068777052324289960711219823015164180800941473996182347895437580413621488138645840049 : Rat) / 1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625)
def q11EdgeS004G023082F00LogP6 : Rat := ((15340788717801261013160048903309940940175172060926578400850872668184764589162756217544253536298635730000873097736683847095994695086241 : Rat) / 6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625)
theorem q11EdgeS004G023082F00LogH6_exact : hsum (q11EdgeS004G023082F00LogY ^ 2) 6 0 = q11EdgeS004G023082F00LogH6 := by
  have hBridge1 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt2 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge6 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge8 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082F00LogH5_exact : hsum (q11EdgeS004G023082F00LogY ^ 2) 5 1 = q11EdgeS004G023082F00LogH5 := by
  have hBridge1 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt2 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge6 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge8 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15763087323263329684209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4299286637621709422775025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH6)) = q11EdgeS004G023082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 5 0 q11EdgeS004G023082F00LogH6 q11EdgeS004G023082F00LogH5 q11EdgeS004G023082F00LogH6_exact hBridge32
theorem q11EdgeS004G023082F00LogH4_exact : hsum (q11EdgeS004G023082F00LogY ^ 2) 4 2 = q11EdgeS004G023082F00LogH4 := by
  have hBridge1 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt2 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge6 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge8 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F00LogH4 = N3.frac (47434020799748173617683156) (425629377124549232854727475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47292153013838803650525275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15763087323263329684209 : Int) * (1 : Int) * (47292153013838803650525275 : Int) = (15763087323263329684209 : Int) * 4299286637621709422775025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH5) = N3.frac (15763087323263329684209) (47292153013838803650525275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47292153013838803650525275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (425629377124549232854727475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47292153013838803650525275 + (15763087323263329684209 : Int) * 9) * (425629377124549232854727475 : Int) = (47434020799748173617683156 : Int) * 9 * 47292153013838803650525275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH5)) = N3.frac (47434020799748173617683156) (425629377124549232854727475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (425629377124549232854727475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (425629377124549232854727475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47434020799748173617683156 : Int) * 425629377124549232854727475 = (47434020799748173617683156 : Int) * 425629377124549232854727475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH5)) = q11EdgeS004G023082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 4 1 q11EdgeS004G023082F00LogH5 q11EdgeS004G023082F00LogH4 q11EdgeS004G023082F00LogH5_exact hBridge32
theorem q11EdgeS004G023082F00LogH3_exact : hsum (q11EdgeS004G023082F00LogY ^ 2) 3 3 = q11EdgeS004G023082F00LogH3 := by
  have hBridge1 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt2 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge6 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge8 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F00LogH3 = N3.frac (203904071103838359181018998413664363936997611188567) (1423257650617308952311544100425781067611225808798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F00LogH4 = N3.frac (47434020799748173617683156) (425629377124549232854727475) := rfl
  have hInt19 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (425629377124549232854727475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203322521516758421758792014346540152515889401256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15763087323263329684209 : Int) * (47434020799748173617683156 : Int) * (203322521516758421758792014346540152515889401256875 : Int) = (83078512439991060318140581017744488729744275956 : Int) * 4299286637621709422775025 * 425629377124549232854727475 := rfl
  have hBridge23 : ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH4) = N3.frac (83078512439991060318140581017744488729744275956) (203322521516758421758792014346540152515889401256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203322521516758421758792014346540152515889401256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1423257650617308952311544100425781067611225808798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 203322521516758421758792014346540152515889401256875 + (83078512439991060318140581017744488729744275956 : Int) * 7) * (1423257650617308952311544100425781067611225808798125 : Int) = (203904071103838359181018998413664363936997611188567 : Int) * 7 * 203322521516758421758792014346540152515889401256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH4)) = N3.frac (203904071103838359181018998413664363936997611188567) (1423257650617308952311544100425781067611225808798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1423257650617308952311544100425781067611225808798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1423257650617308952311544100425781067611225808798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203904071103838359181018998413664363936997611188567 : Int) * 1423257650617308952311544100425781067611225808798125 = (203904071103838359181018998413664363936997611188567 : Int) * 1423257650617308952311544100425781067611225808798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH4)) = q11EdgeS004G023082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 3 2 q11EdgeS004G023082F00LogH4 q11EdgeS004G023082F00LogH3 q11EdgeS004G023082F00LogH4_exact hBridge32
theorem q11EdgeS004G023082F00LogH2_exact : hsum (q11EdgeS004G023082F00LogY ^ 2) 2 4 = q11EdgeS004G023082F00LogH2 := by
  have hBridge1 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt2 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge6 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge8 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F00LogH2 = N3.frac (1227012677516751473450683577353979922621273924890694816545238031892764604128) (6118992599191863871998917164403462071637013398830904933380380090897516828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F00LogH3 = N3.frac (203904071103838359181018998413664363936997611188567) (1423257650617308952311544100425781067611225808798125) := rfl
  have hInt19 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1423257650617308952311544100425781067611225808798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6118992599191863871998917164403462071637013398830904933380380090897516828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15763087323263329684209 : Int) * (203904071103838359181018998413664363936997611188567 : Int) * (6118992599191863871998917164403462071637013398830904933380380090897516828125 : Int) = (3214157678378699050900144473287508293871245124513829869162013713261238503 : Int) * 4299286637621709422775025 * 1423257650617308952311544100425781067611225808798125 := rfl
  have hBridge23 : ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH3) = N3.frac (3214157678378699050900144473287508293871245124513829869162013713261238503) (6118992599191863871998917164403462071637013398830904933380380090897516828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6118992599191863871998917164403462071637013398830904933380380090897516828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6118992599191863871998917164403462071637013398830904933380380090897516828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6118992599191863871998917164403462071637013398830904933380380090897516828125 + (3214157678378699050900144473287508293871245124513829869162013713261238503 : Int) * 5) * (6118992599191863871998917164403462071637013398830904933380380090897516828125 : Int) = (1227012677516751473450683577353979922621273924890694816545238031892764604128 : Int) * 5 * 6118992599191863871998917164403462071637013398830904933380380090897516828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH3)) = N3.frac (1227012677516751473450683577353979922621273924890694816545238031892764604128) (6118992599191863871998917164403462071637013398830904933380380090897516828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6118992599191863871998917164403462071637013398830904933380380090897516828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6118992599191863871998917164403462071637013398830904933380380090897516828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1227012677516751473450683577353979922621273924890694816545238031892764604128 : Int) * 6118992599191863871998917164403462071637013398830904933380380090897516828125 = (1227012677516751473450683577353979922621273924890694816545238031892764604128 : Int) * 6118992599191863871998917164403462071637013398830904933380380090897516828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH3)) = q11EdgeS004G023082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 2 3 q11EdgeS004G023082F00LogH3 q11EdgeS004G023082F00LogH2 q11EdgeS004G023082F00LogH3_exact hBridge32
theorem q11EdgeS004G023082F00LogH1_exact : hsum (q11EdgeS004G023082F00LogY ^ 2) 1 5 = q11EdgeS004G023082F00LogH1 := by
  have hBridge1 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt2 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge6 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge8 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F00LogH1 = N3.frac (26365327641359055804212795538792591977695947764558988844588015468856615418523932739951018070881022381) (78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F00LogH2 = N3.frac (1227012677516751473450683577353979922621273924890694816545238031892764604128) (6118992599191863871998917164403462071637013398830904933380380090897516828125) := rfl
  have hInt19 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6118992599191863871998917164403462071637013398830904933380380090897516828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26307303117411712700816246637541539633428464574881824388763537054074326144085769994021715073467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15763087323263329684209 : Int) * (1227012677516751473450683577353979922621273924890694816545238031892764604128 : Int) * (26307303117411712700816246637541539633428464574881824388763537054074326144085769994021715073467578125 : Int) = (19341507982447701132182967083684114755827729892388151941492804927429758146054248643100999137814752 : Int) * 4299286637621709422775025 * 6118992599191863871998917164403462071637013398830904933380380090897516828125 := rfl
  have hBridge23 : ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH2) = N3.frac (19341507982447701132182967083684114755827729892388151941492804927429758146054248643100999137814752) (26307303117411712700816246637541539633428464574881824388763537054074326144085769994021715073467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26307303117411712700816246637541539633428464574881824388763537054074326144085769994021715073467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26307303117411712700816246637541539633428464574881824388763537054074326144085769994021715073467578125 + (19341507982447701132182967083684114755827729892388151941492804927429758146054248643100999137814752 : Int) * 3) * (78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375 : Int) = (26365327641359055804212795538792591977695947764558988844588015468856615418523932739951018070881022381 : Int) * 3 * 26307303117411712700816246637541539633428464574881824388763537054074326144085769994021715073467578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH2)) = N3.frac (26365327641359055804212795538792591977695947764558988844588015468856615418523932739951018070881022381) (78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26365327641359055804212795538792591977695947764558988844588015468856615418523932739951018070881022381 : Int) * 78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375 = (26365327641359055804212795538792591977695947764558988844588015468856615418523932739951018070881022381 : Int) * 78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH2)) = q11EdgeS004G023082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 1 4 q11EdgeS004G023082F00LogH2 q11EdgeS004G023082F00LogH1 q11EdgeS004G023082F00LogH2_exact hBridge32
theorem q11EdgeS004G023082F00LogH0_exact : hsum (q11EdgeS004G023082F00LogY ^ 2) 0 6 = q11EdgeS004G023082F00LogH0 := by
  have hBridge1 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt2 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge6 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge8 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082F00LogH0 = N3.frac (113241169751857847076609620527879876881360714509037056207866279672897384436746793528952032576466012581304228724336136750088668) (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082F00LogH1 = N3.frac (26365327641359055804212795538792591977695947764558988844588015468856615418523932739951018070881022381) (78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375) := rfl
  have hInt19 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15763087323263329684209 : Int) * (26365327641359055804212795538792591977695947764558988844588015468856615418523932739951018070881022381 : Int) * (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 : Int) = (138532987305730398813500728774812741770332610070208415479361347269819777233513654385895672057122872347317842688333263760543 : Int) * 4299286637621709422775025 * 78921909352235138102448739912624618900285393724645473166290611162222978432257309982065145220402734375 := rfl
  have hBridge23 : ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH1) = N3.frac (138532987305730398813500728774812741770332610070208415479361347269819777233513654385895672057122872347317842688333263760543) (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 + (138532987305730398813500728774812741770332610070208415479361347269819777233513654385895672057122872347317842688333263760543 : Int) * 1) * (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 : Int) = (113241169751857847076609620527879876881360714509037056207866279672897384436746793528952032576466012581304228724336136750088668 : Int) * 1 * 113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH1)) = N3.frac (113241169751857847076609620527879876881360714509037056207866279672897384436746793528952032576466012581304228724336136750088668) (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113241169751857847076609620527879876881360714509037056207866279672897384436746793528952032576466012581304228724336136750088668 : Int) * 113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 = (113241169751857847076609620527879876881360714509037056207866279672897384436746793528952032576466012581304228724336136750088668 : Int) * 113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082F00LogY ^ 2) * q11EdgeS004G023082F00LogH1)) = q11EdgeS004G023082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 0 5 q11EdgeS004G023082F00LogH1 q11EdgeS004G023082F00LogH0 q11EdgeS004G023082F00LogH1_exact hBridge32
theorem q11EdgeS004G023082F00LogP0_exact : (q11EdgeS004G023082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082F00LogP0 := by
  have hBridge1 : q11EdgeS004G023082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082F00LogP1_exact : (q11EdgeS004G023082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082F00LogP1 := by
  have hBridge1 : q11EdgeS004G023082F00LogP1 = N3.frac (15763087323263329684209) (4299286637621709422775025) := rfl
  have hBridge2 : q11EdgeS004G023082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt4 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge8 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge10 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15763087323263329684209 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 1 * 4299286637621709422775025 := rfl
  have hBridge15 : (q11EdgeS004G023082F00LogP0 * (q11EdgeS004G023082F00LogY ^ 2)) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15763087323263329684209 : Int) * 4299286637621709422775025 = (15763087323263329684209 : Int) * 4299286637621709422775025 := rfl
  have hBridge19 : (q11EdgeS004G023082F00LogP0 * (q11EdgeS004G023082F00LogY ^ 2)) = q11EdgeS004G023082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 0 q11EdgeS004G023082F00LogP0 q11EdgeS004G023082F00LogP1 q11EdgeS004G023082F00LogP0_exact hBridge19
theorem q11EdgeS004G023082F00LogP2_exact : (q11EdgeS004G023082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082F00LogP2 := by
  have hBridge1 : q11EdgeS004G023082F00LogP2 = N3.frac (248474921960825083942918304887599611663955681) (18483865592432583796253819486049104774171763750625) := rfl
  have hBridge2 : q11EdgeS004G023082F00LogP1 = N3.frac (15763087323263329684209) (4299286637621709422775025) := rfl
  have hBridge3 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt4 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge8 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge10 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge9.trans hBridge8
  have hInt11 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18483865592432583796253819486049104774171763750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15763087323263329684209 : Int) * (15763087323263329684209 : Int) * (18483865592432583796253819486049104774171763750625 : Int) = (248474921960825083942918304887599611663955681 : Int) * 4299286637621709422775025 * 4299286637621709422775025 := rfl
  have hBridge15 : (q11EdgeS004G023082F00LogP1 * (q11EdgeS004G023082F00LogY ^ 2)) = N3.frac (248474921960825083942918304887599611663955681) (18483865592432583796253819486049104774171763750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18483865592432583796253819486049104774171763750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18483865592432583796253819486049104774171763750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (248474921960825083942918304887599611663955681 : Int) * 18483865592432583796253819486049104774171763750625 = (248474921960825083942918304887599611663955681 : Int) * 18483865592432583796253819486049104774171763750625 := rfl
  have hBridge19 : (q11EdgeS004G023082F00LogP1 * (q11EdgeS004G023082F00LogY ^ 2)) = q11EdgeS004G023082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 1 q11EdgeS004G023082F00LogP1 q11EdgeS004G023082F00LogP2 q11EdgeS004G023082F00LogP1_exact hBridge19
theorem q11EdgeS004G023082F00LogP3_exact : (q11EdgeS004G023082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082F00LogP3 := by
  have hBridge1 : q11EdgeS004G023082F00LogP3 = N3.frac (3916731892509527006054826375822144972327759918184432445505501541329) (79467436353141089246739183953291715216065109075726038095849092089578140625) := rfl
  have hBridge2 : q11EdgeS004G023082F00LogP2 = N3.frac (248474921960825083942918304887599611663955681) (18483865592432583796253819486049104774171763750625) := rfl
  have hBridge3 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt4 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge8 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge10 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge9.trans hBridge8
  have hInt11 : (18483865592432583796253819486049104774171763750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79467436353141089246739183953291715216065109075726038095849092089578140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (248474921960825083942918304887599611663955681 : Int) * (15763087323263329684209 : Int) * (79467436353141089246739183953291715216065109075726038095849092089578140625 : Int) = (3916731892509527006054826375822144972327759918184432445505501541329 : Int) * 18483865592432583796253819486049104774171763750625 * 4299286637621709422775025 := rfl
  have hBridge15 : (q11EdgeS004G023082F00LogP2 * (q11EdgeS004G023082F00LogY ^ 2)) = N3.frac (3916731892509527006054826375822144972327759918184432445505501541329) (79467436353141089246739183953291715216065109075726038095849092089578140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79467436353141089246739183953291715216065109075726038095849092089578140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79467436353141089246739183953291715216065109075726038095849092089578140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3916731892509527006054826375822144972327759918184432445505501541329 : Int) * 79467436353141089246739183953291715216065109075726038095849092089578140625 = (3916731892509527006054826375822144972327759918184432445505501541329 : Int) * 79467436353141089246739183953291715216065109075726038095849092089578140625 := rfl
  have hBridge19 : (q11EdgeS004G023082F00LogP2 * (q11EdgeS004G023082F00LogY ^ 2)) = q11EdgeS004G023082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 2 q11EdgeS004G023082F00LogP2 q11EdgeS004G023082F00LogP3 q11EdgeS004G023082F00LogP2_exact hBridge19
theorem q11EdgeS004G023082F00LogP4_exact : (q11EdgeS004G023082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082F00LogP4 := by
  have hBridge1 : q11EdgeS004G023082F00LogP4 = N3.frac (61739786843438115578254830566716461776453467555632630320597533945374977794517328332173761) (341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625) := rfl
  have hBridge2 : q11EdgeS004G023082F00LogP3 = N3.frac (3916731892509527006054826375822144972327759918184432445505501541329) (79467436353141089246739183953291715216065109075726038095849092089578140625) := rfl
  have hBridge3 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt4 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge8 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge10 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge9.trans hBridge8
  have hInt11 : (79467436353141089246739183953291715216065109075726038095849092089578140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3916731892509527006054826375822144972327759918184432445505501541329 : Int) * (15763087323263329684209 : Int) * (341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625 : Int) = (61739786843438115578254830566716461776453467555632630320597533945374977794517328332173761 : Int) * 79467436353141089246739183953291715216065109075726038095849092089578140625 * 4299286637621709422775025 := rfl
  have hBridge15 : (q11EdgeS004G023082F00LogP3 * (q11EdgeS004G023082F00LogY ^ 2)) = N3.frac (61739786843438115578254830566716461776453467555632630320597533945374977794517328332173761) (341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61739786843438115578254830566716461776453467555632630320597533945374977794517328332173761 : Int) * 341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625 = (61739786843438115578254830566716461776453467555632630320597533945374977794517328332173761 : Int) * 341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625 := rfl
  have hBridge19 : (q11EdgeS004G023082F00LogP3 * (q11EdgeS004G023082F00LogY ^ 2)) = q11EdgeS004G023082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 3 q11EdgeS004G023082F00LogP3 q11EdgeS004G023082F00LogP4 q11EdgeS004G023082F00LogP3_exact hBridge19
theorem q11EdgeS004G023082F00LogP5_exact : (q11EdgeS004G023082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082F00LogP5 := by
  have hBridge1 : q11EdgeS004G023082F00LogP5 = N3.frac (973209651332779463979211066068777052324289960711219823015164180800941473996182347895437580413621488138645840049) (1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625) := rfl
  have hBridge2 : q11EdgeS004G023082F00LogP4 = N3.frac (61739786843438115578254830566716461776453467555632630320597533945374977794517328332173761) (341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625) := rfl
  have hBridge3 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt4 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge8 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge10 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge9.trans hBridge8
  have hInt11 : (341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61739786843438115578254830566716461776453467555632630320597533945374977794517328332173761 : Int) * (15763087323263329684209 : Int) * (1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625 : Int) = (973209651332779463979211066068777052324289960711219823015164180800941473996182347895437580413621488138645840049 : Int) * 341653287239113151958652553734305709525044994478984732321604377325640599273841168753528767187890625 * 4299286637621709422775025 := rfl
  have hBridge15 : (q11EdgeS004G023082F00LogP4 * (q11EdgeS004G023082F00LogY ^ 2)) = N3.frac (973209651332779463979211066068777052324289960711219823015164180800941473996182347895437580413621488138645840049) (1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (973209651332779463979211066068777052324289960711219823015164180800941473996182347895437580413621488138645840049 : Int) * 1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625 = (973209651332779463979211066068777052324289960711219823015164180800941473996182347895437580413621488138645840049 : Int) * 1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625 := rfl
  have hBridge19 : (q11EdgeS004G023082F00LogP4 * (q11EdgeS004G023082F00LogY ^ 2)) = q11EdgeS004G023082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 4 q11EdgeS004G023082F00LogP4 q11EdgeS004G023082F00LogP5 q11EdgeS004G023082F00LogP4_exact hBridge19
theorem q11EdgeS004G023082F00LogP6_exact : (q11EdgeS004G023082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082F00LogP6 := by
  have hBridge1 : q11EdgeS004G023082F00LogP6 = N3.frac (15340788717801261013160048903309940940175172060926578400850872668184764589162756217544253536298635730000873097736683847095994695086241) (6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625) := rfl
  have hBridge2 : q11EdgeS004G023082F00LogP5 = N3.frac (973209651332779463979211066068777052324289960711219823015164180800941473996182347895437580413621488138645840049) (1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625) := rfl
  have hBridge3 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hInt4 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge8 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge10 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge9.trans hBridge8
  have hInt11 : (1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (973209651332779463979211066068777052324289960711219823015164180800941473996182347895437580413621488138645840049 : Int) * (15763087323263329684209 : Int) * (6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625 : Int) = (15340788717801261013160048903309940940175172060926578400850872668184764589162756217544253536298635730000873097736683847095994695086241 : Int) * 1468865412526650865945404153235130703111563401285283737563466471761396943630042595773586193563751814402037803657763681640625 * 4299286637621709422775025 := rfl
  have hBridge15 : (q11EdgeS004G023082F00LogP5 * (q11EdgeS004G023082F00LogY ^ 2)) = N3.frac (15340788717801261013160048903309940940175172060926578400850872668184764589162756217544253536298635730000873097736683847095994695086241) (6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15340788717801261013160048903309940940175172060926578400850872668184764589162756217544253536298635730000873097736683847095994695086241 : Int) * 6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625 = (15340788717801261013160048903309940940175172060926578400850872668184764589162756217544253536298635730000873097736683847095994695086241 : Int) * 6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625 := rfl
  have hBridge19 : (q11EdgeS004G023082F00LogP5 * (q11EdgeS004G023082F00LogY ^ 2)) = q11EdgeS004G023082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00LogY ^ 2) 5 q11EdgeS004G023082F00LogP5 q11EdgeS004G023082F00LogP6 q11EdgeS004G023082F00LogP5_exact hBridge19
def q11EdgeS004G023082F00LogPositive : QI := ⟨((269131707711 : Rat) / 137438953472), ((1076526830845 : Rat) / 549755813888)⟩
theorem q11EdgeS004G023082F00LogPositive_exact : logPos q11EdgeS004G023082F00LogArgument q11EdgeS004G023082F00LogK = q11EdgeS004G023082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082F00LogArgument q11EdgeS004G023082F00LogK q11EdgeS004G023082F00LogDown q11EdgeS004G023082F00LogUp q11EdgeS004G023082F00LogY q11EdgeS004G023082F00LogH0 q11EdgeS004G023082F00LogP6 q11EdgeS004G023082F00LogPositive
    q11EdgeS004G023082F00LogDown_exact q11EdgeS004G023082F00LogUp_exact q11EdgeS004G023082F00LogY_exact q11EdgeS004G023082F00LogH0_exact q11EdgeS004G023082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F00LogDown = N3.frac (973960493479) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082F00LogUp = N3.frac (121745061685) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G023082F00LogY = N3.frac (-125551134297) (2073472121255) := rfl
  have hBridge7 : q11EdgeS004G023082F00LogH0 = N3.frac (113241169751857847076609620527879876881360714509037056207866279672897384436746793528952032576466012581304228724336136750088668) (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125) := rfl
  have hBridge8 : q11EdgeS004G023082F00LogP6 = N3.frac (15340788717801261013160048903309940940175172060926578400850872668184764589162756217544253536298635730000873097736683847095994695086241) (6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (973960493479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 973960493478 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2073472121255 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2073472121254 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-125551134297 : Int) * 1 < (0 : Int) * 2073472121255 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125551134296 rfl
  have hBridge16 : q11EdgeS004G023082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G023082F00LogY) = N3.frac (125551134297) (2073472121255) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-125551134297) (2073472121255))
  have hInt18 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-125551134297 : Int) * (113241169751857847076609620527879876881360714509037056207866279672897384436746793528952032576466012581304228724336136750088668 : Int) * (234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875 : Int) = (-14217557311464878723568703314338054455015544603423987864103356827029700744518034376137587199679003267251418851983131297280539482725846396 : Int) * 2073472121255 * 113102636764552116677796119799105064139590381898966847792386918325627564659513279874566136904408889708956910881647803486328125 := rfl
  have hBridge22 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogH0) = N3.frac (-14217557311464878723568703314338054455015544603423987864103356827029700744518034376137587199679003267251418851983131297280539482725846396) (234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14217557311464878723568703314338054455015544603423987864103356827029700744518034376137587199679003267251418851983131297280539482725846396 : Int) * (234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875 : Int) = (-28435114622929757447137406628676108910031089206847975728206713654059401489036068752275174399358006534502837703966262594561078965451692792 : Int) * 1 * 234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogH0)) = N3.frac (-28435114622929757447137406628676108910031089206847975728206713654059401489036068752275174399358006534502837703966262594561078965451692792) (234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13094128722638683732805832730794363734944668222257365115375043827944612954688741683601488886895973939870830015057646538664317848245208103654014247302552490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125551134297 : Int) * (15340788717801261013160048903309940940175172060926578400850872668184764589162756217544253536298635730000873097736683847095994695086241 : Int) * (13094128722638683732805832730794363734944668222257365115375043827944612954688741683601488886895973939870830015057646538664317848245208103654014247302552490234375 : Int) = (1926053424530568556019207584214553962795071470126475111061927413432912098143303236659570323276447178835222250221192800430179843413572209787907577 : Int) * 2073472121255 * 6315073440540529942079697533374282037879508244711089854568493576109021189381567421763848829846983261300309175184742066272618391933368277832275390625 := rfl
  have hBridge32 : ((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) = N3.frac (1926053424530568556019207584214553962795071470126475111061927413432912098143303236659570323276447178835222250221192800430179843413572209787907577) (13094128722638683732805832730794363734944668222257365115375043827944612954688741683601488886895973939870830015057646538664317848245208103654014247302552490234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2073472121255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-125551134297 : Int) * (-125551134297 : Int) * (4299286637621709422775025 : Int) = (15763087323263329684209 : Int) * 2073472121255 * 2073472121255 := rfl
  have hBridge37 : (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) = N3.frac (15763087323263329684209) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G023082F00LogY ^ 2) = (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogY) := pow_two q11EdgeS004G023082F00LogY
  have hBridge39 : (q11EdgeS004G023082F00LogY ^ 2) = N3.frac (15763087323263329684209) (4299286637621709422775025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4299286637621709422775025 - (15763087323263329684209 : Int) * 1) * (4299286637621709422775025 : Int) = (4283523550298446093090816 : Int) * 1 * 4299286637621709422775025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2)) = N3.frac (4283523550298446093090816) (4299286637621709422775025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13094128722638683732805832730794363734944668222257365115375043827944612954688741683601488886895973939870830015057646538664317848245208103654014247302552490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4299286637621709422775025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13046119852359873214778396998884214865004491772541709025543951174925196656394714394276939295450144349821837224732672812306299504770141176469755474739200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4283523550298446093090816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1926053424530568556019207584214553962795071470126475111061927413432912098143303236659570323276447178835222250221192800430179843413572209787907577 : Int) * 4299286637621709422775025 * (13046119852359873214778396998884214865004491772541709025543951174925196656394714394276939295450144349821837224732672812306299504770141176469755474739200000000000 : Int) = (1926053424530568556019207584214553962795071470126475111061927413432912098143303236659570323276447178835222250221192800430179843413572209787907577 : Int) * 13094128722638683732805832730794363734944668222257365115375043827944612954688741683601488886895973939870830015057646538664317848245208103654014247302552490234375 * (4283523550298446093090816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) / ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2))) = N3.frac (1926053424530568556019207584214553962795071470126475111061927413432912098143303236659570323276447178835222250221192800430179843413572209787907577) (13046119852359873214778396998884214865004491772541709025543951174925196656394714394276939295450144349821837224732672812306299504770141176469755474739200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13046119852359873214778396998884214865004491772541709025543951174925196656394714394276939295450144349821837224732672812306299504770141176469755474739200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6523059926179936607389198499442107432502245886270854512771975587462598328197357197138469647725072174910918612366336406153149752385070588234877737369600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1926053424530568556019207584214553962795071470126475111061927413432912098143303236659570323276447178835222250221192800430179843413572209787907577 : Int) * (6523059926179936607389198499442107432502245886270854512771975587462598328197357197138469647725072174910918612366336406153149752385070588234877737369600000000000 : Int) = (1926053424530568556019207584214553962795071470126475111061927413432912098143303236659570323276447178835222250221192800430179843413572209787907577 : Int) * 1 * 13046119852359873214778396998884214865004491772541709025543951174925196656394714394276939295450144349821837224732672812306299504770141176469755474739200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) / ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2)))) = N3.frac (1926053424530568556019207584214553962795071470126475111061927413432912098143303236659570323276447178835222250221192800430179843413572209787907577) (6523059926179936607389198499442107432502245886270854512771975587462598328197357197138469647725072174910918612366336406153149752385070588234877737369600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G023082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G023082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G023082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G023082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((121745061685 : Int) * 1099511627776 - (973960493479 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G023082F00LogUp - q11EdgeS004G023082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (973960493479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (973960493479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (973960493479 : Int) = (1 : Int) * 1099511627776 * (973960493479 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G023082F00LogUp - q11EdgeS004G023082F00LogDown) / q11EdgeS004G023082F00LogDown) = N3.frac (1) (973960493479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6523059926179936607389198499442107432502245886270854512771975587462598328197357197138469647725072174910918612366336406153149752385070588234877737369600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (100455122863171023753793656891408454460534586648571159496688424046924014254239300835932432574966111493628146630441580654758506186730087058817117155491840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28435114622929757447137406628676108910031089206847975728206713654059401489036068752275174399358006534502837703966262594561078965451692792 : Int) * 6523059926179936607389198499442107432502245886270854512771975587462598328197357197138469647725072174910918612366336406153149752385070588234877737369600000000000 - (1926053424530568556019207584214553962795071470126475111061927413432912098143303236659570323276447178835222250221192800430179843413572209787907577 : Int) * 234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875) * (100455122863171023753793656891408454460534586648571159496688424046924014254239300835932432574966111493628146630441580654758506186730087058817117155491840000000000 : Int) = (-12180248314275563149863125678054964669125088807802551233169988728088833226416933883978119534952978172561521841637589318511224910969542588048433593145542992636513 : Int) * 234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875 * 6523059926179936607389198499442107432502245886270854512771975587462598328197357197138469647725072174910918612366336406153149752385070588234877737369600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) / ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2))))) = N3.frac (-12180248314275563149863125678054964669125088807802551233169988728088833226416933883978119534952978172561521841637589318511224910969542588048433593145542992636513) (100455122863171023753793656891408454460534586648571159496688424046924014254239300835932432574966111493628146630441580654758506186730087058817117155491840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G023082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (100455122863171023753793656891408454460534586648571159496688424046924014254239300835932432574966111493628146630441580654758506186730087058817117155491840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12180248314275563149863125678054964669125088807802551233169988728088833226416933883978119534952978172561521841637589318511224910969542588048433593145542992636513 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 100455122863171023753793656891408454460534586648571159496688424046924014254239300835932432574966111493628146630441580654758506186730087058817117155491840000000000) * (4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000 : Int) = (9604995470798541227076430009729833142099792259837259681577272339265959180019106486369616055971411928185789043978538076417118262464743008315242442181099739518580993596483 : Int) * 100455122863171023753793656891408454460534586648571159496688424046924014254239300835932432574966111493628146630441580654758506186730087058817117155491840000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) / ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2))))) + ((q11EdgeS004G023082F00LogK : Rat) * L2.lo)) = N3.frac (9604995470798541227076430009729833142099792259837259681577272339265959180019106486369616055971411928185789043978538076417118262464743008315242442181099739518580993596483) (4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6523059926179936607389198499442107432502245886270854512771975587462598328197357197138469647725072174910918612366336406153149752385070588234877737369600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28435114622929757447137406628676108910031089206847975728206713654059401489036068752275174399358006534502837703966262594561078965451692792 : Int) * 6523059926179936607389198499442107432502245886270854512771975587462598328197357197138469647725072174910918612366336406153149752385070588234877737369600000000000 + (1926053424530568556019207584214553962795071470126475111061927413432912098143303236659570323276447178835222250221192800430179843413572209787907577 : Int) * 234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875) * (502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000 : Int) = (-60901241571377519137088250682717196387657474997702485724843544163277062595263000751427483606066445288977824635322405968329590491156446692546282275607407625415707 : Int) * 234515164171729627357910183878258481792129300582846344985001217380351419323660672237359148209975439706710225579162263344608161734716796875 * 6523059926179936607389198499442107432502245886270854512771975587462598328197357197138469647725072174910918612366336406153149752385070588234877737369600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) / ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2))))) = N3.frac (-60901241571377519137088250682717196387657474997702485724843544163277062595263000751427483606066445288977824635322405968329590491156446692546282275607407625415707) (502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (973960493479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-60901241571377519137088250682717196387657474997702485724843544163277062595263000751427483606066445288977824635322405968329590491156446692546282275607407625415707 : Int) * 973960493479 + (1 : Int) * 502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000) * (502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000 : Int) = (-60901241570861814837295022047961872930806292085839800634945724622641561109608577128268543432620898951202074770616593360016612786123521696662615193162607625415707 : Int) * 502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000 * 973960493479 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) / ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2))))) + ((q11EdgeS004G023082F00LogUp - q11EdgeS004G023082F00LogDown) / q11EdgeS004G023082F00LogDown)) = N3.frac (-60901241570861814837295022047961872930806292085839800634945724622641561109608577128268543432620898951202074770616593360016612786123521696662615193162607625415707) (502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G023082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-60901241570861814837295022047961872930806292085839800634945724622641561109608577128268543432620898951202074770616593360016612786123521696662615193162607625415707 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000) * (4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000 : Int) = (9604995470803580298497596349429642866427195158338666735755126224202787035633622293521236314330372684280950381148419374316961367622758779344548402780377655960466879898557 : Int) * 502275614315855118768968284457042272302672933242855797483442120234620071271196504179662162874830557468140733152207903273792530933650435294085585777459200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) / ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2))))) + ((q11EdgeS004G023082F00LogUp - q11EdgeS004G023082F00LogDown) / q11EdgeS004G023082F00LogDown)) + ((q11EdgeS004G023082F00LogK : Rat) * L2.hi)) = N3.frac (9604995470803580298497596349429642866427195158338666735755126224202787035633622293521236314330372684280950381148419374316961367622758779344548402780377655960466879898557) (4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2153053661688 : Int) * 4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000 ≤ (9604995470798541227076430009729833142099792259837259681577272339265959180019106486369616055971411928185789043978538076417118262464743008315242442181099739518580993596483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2429737777709187629593327548527583999229545468464487530976617407711911349506268242789982895670352129127915814361934831664598927851055448578155049580582866964455838711808 rfl
  have hInt115 : (9604995470798541227076430009729833142099792259837259681577272339265959180019106486369616055971411928185789043978538076417118262464743008315242442181099739518580993596483 : Int) * 1099511627776 < ((2153053661688 : Int)+1) * 4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2475297518344085014634878354373219441226244895235276116322622047704300284001510118339530413654165033646896032827595473743531257047874583590649499027417133035544161288191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) / ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2))))) + ((q11EdgeS004G023082F00LogK : Rat) * L2.lo))) = N3.frac (2153053661688) 1099511627776 := root129_rdn_cert (2153053661688 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2153053661690 : Int)-1) * 4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000 < (9604995470803580298497596349429642866427195158338666735755126224202787035633622293521236314330372684280950381148419374316961367622758779344548402780377655960466879898557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3065220102422038809162682838323368252636336270225870320854380408911475611358982185739081036240390355350062861728467293556730841664025154460732858200247822198300823519231 rfl
  have hInt119 : (9604995470803580298497596349429642866427195158338666735755126224202787035633622293521236314330372684280950381148419374316961367622758779344548402780377655960466879898557 : Int) * 1099511627776 ≤ (2153053661690 : Int) * 4905035296053272644228205902900803440455790363699763647299239455416211633507778361129513309324517162774811847189530305408130184898930032168804548608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839815193631233835065523064577435187819454093473893326444859046504736022148796175390432273084126807424748985461063011851399343234904877708071690407752177801699176480768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) / ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2))))) + ((q11EdgeS004G023082F00LogUp - q11EdgeS004G023082F00LogDown) / q11EdgeS004G023082F00LogDown)) + ((q11EdgeS004G023082F00LogK : Rat) * L2.hi))) = N3.frac (2153053661690) 1099511627776 := root129_rup_cert (2153053661690 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G023082F00LogPositive.lo = N3.frac (269131707711) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G023082F00LogPositive.hi = N3.frac (1076526830845) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2153053661688 : Int) * 137438953472 = (269131707711 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) / ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2))))) + ((q11EdgeS004G023082F00LogK : Rat) * L2.lo))) = q11EdgeS004G023082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2153053661690 : Int) * 549755813888 = (1076526830845 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G023082F00LogY * q11EdgeS004G023082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082F00LogY) * q11EdgeS004G023082F00LogP6) / ((1 : Rat) - (q11EdgeS004G023082F00LogY ^ 2))))) + ((q11EdgeS004G023082F00LogUp - q11EdgeS004G023082F00LogDown) / q11EdgeS004G023082F00LogDown)) + ((q11EdgeS004G023082F00LogK : Rat) * L2.hi))) = q11EdgeS004G023082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G023082F00LogValue : QI := ⟨((269131707711 : Rat) / 137438953472), ((1076526830845 : Rat) / 549755813888)⟩
theorem q11EdgeS004G023082F00LogValue_exact : logI q11EdgeS004G023082F00LogArgument = q11EdgeS004G023082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082F00LogArgument q11EdgeS004G023082F00LogK q11EdgeS004G023082F00LogPositive q11EdgeS004G023082F00LogValue q11EdgeS004G023082F00LogK_exact q11EdgeS004G023082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F00LogArgument = N3.frac (945087764012637615896583341784448623183001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (945087764012637615896583341784448623183001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945087764012637615896583341784448623183000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082F00LogPositive.lo = N3.frac (269131707711) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G023082F00LogPositive.hi = N3.frac (1076526830845) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G023082F00LogValue.lo = N3.frac (269131707711) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G023082F00LogValue.hi = N3.frac (1076526830845) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (269131707711 : Int) * 137438953472 = (269131707711 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G023082F00LogPositive.lo = q11EdgeS004G023082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1076526830845 : Int) * 549755813888 = (1076526830845 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G023082F00LogPositive.hi = q11EdgeS004G023082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082F00AtanMagnitude : Rat := ((926681386365500466501 : Rat) / 293852636837500000000)
def q11EdgeS004G023082F00AtanReduced : Rat := ((293852636837500000000 : Rat) / 926681386365500466501)
def q11EdgeS004G023082F00AtanRatio : Rat := ((248729160984499533499 : Rat) / 4000578182299501866004)
def q11EdgeS004G023082F00AtanDown : Rat := ((8545033749 : Rat) / 137438953472)
def q11EdgeS004G023082F00AtanUp : Rat := ((68360269993 : Rat) / 1099511627776)
def q11EdgeS004G023082F00AtanIndex : Nat := 1
theorem q11EdgeS004G023082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082F00AtanArgument = q11EdgeS004G023082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082F00AtanArgument = N3.frac (926681386365500466501) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (0 : Int) * 293852636837500000000 ≤ (926681386365500466501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 926681386365500466501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082F00AtanMagnitude = N3.frac (926681386365500466501) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (926681386365500466501 : Int) * 293852636837500000000 = (926681386365500466501 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082F00AtanArgument = q11EdgeS004G023082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082F00AtanMagnitude = q11EdgeS004G023082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G023082F00AtanMagnitude = N3.frac (926681386365500466501) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (1 : Int) * 293852636837500000000 < (926681386365500466501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632828749528000466500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (926681386365500466501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (926681386365500466501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293852636837500000000 * (926681386365500466501 : Int) = (293852636837500000000 : Int) * 1 * (926681386365500466501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082F00AtanMagnitude) = N3.frac (293852636837500000000) (926681386365500466501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082F00AtanReduced = N3.frac (293852636837500000000) (926681386365500466501) := rfl
  have hInt14 : (926681386365500466501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (926681386365500466501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293852636837500000000 : Int) * 926681386365500466501 = (293852636837500000000 : Int) * 926681386365500466501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082F00AtanMagnitude) = q11EdgeS004G023082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082F00AtanIndex_exact : atIdx q11EdgeS004G023082F00AtanReduced = q11EdgeS004G023082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G023082F00AtanReduced = N3.frac (293852636837500000000) (926681386365500466501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (926681386365500466501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926681386365500466500 rfl
  have hInt12 : (1 : Int) * 926681386365500466501 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1424139708334499533499 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (926681386365500466501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926681386365500466500 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (293852636837500000000 : Int) * 8 < (3 : Int) * 926681386365500466501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429223064396501399502 rfl
  have hBridge25 : q11EdgeS004G023082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G023082F00AtanIndex]
theorem q11EdgeS004G023082F00AtanRatio_exact : (q11EdgeS004G023082F00AtanReduced - (q11EdgeS004G023082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082F00AtanReduced * ((q11EdgeS004G023082F00AtanIndex : Rat) / 4)) = q11EdgeS004G023082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G023082F00AtanReduced = N3.frac (293852636837500000000) (926681386365500466501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G023082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G023082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G023082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (926681386365500466501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3706725545462001866004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293852636837500000000 : Int) * 4 - (1 : Int) * 926681386365500466501) * (3706725545462001866004 : Int) = (248729160984499533499 : Int) * 926681386365500466501 * 4 := rfl
  have hBridge16 : (q11EdgeS004G023082F00AtanReduced - ((q11EdgeS004G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (248729160984499533499) (3706725545462001866004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (926681386365500466501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (926681386365500466501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293852636837500000000 : Int) * (1 : Int) * (926681386365500466501 : Int) = (73463159209375000000 : Int) * 926681386365500466501 * 4 := rfl
  have hBridge22 : (q11EdgeS004G023082F00AtanReduced * ((q11EdgeS004G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (73463159209375000000) (926681386365500466501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926681386365500466501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (926681386365500466501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 926681386365500466501 + (73463159209375000000 : Int) * 1) * (926681386365500466501 : Int) = (1000144545574875466501 : Int) * 1 * 926681386365500466501 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082F00AtanReduced * ((q11EdgeS004G023082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1000144545574875466501) (926681386365500466501) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3706725545462001866004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (926681386365500466501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4000578182299501866004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1000144545574875466501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (248729160984499533499 : Int) * 926681386365500466501 * (4000578182299501866004 : Int) = (248729160984499533499 : Int) * 3706725545462001866004 * (1000144545574875466501 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082F00AtanReduced - ((q11EdgeS004G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082F00AtanReduced * ((q11EdgeS004G023082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (248729160984499533499) (4000578182299501866004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082F00AtanRatio = N3.frac (248729160984499533499) (4000578182299501866004) := rfl
  have hInt35 : (4000578182299501866004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4000578182299501866004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (248729160984499533499 : Int) * 4000578182299501866004 = (248729160984499533499 : Int) * 4000578182299501866004 := rfl
  have hBridge38 : ((q11EdgeS004G023082F00AtanReduced - ((q11EdgeS004G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082F00AtanReduced * ((q11EdgeS004G023082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082F00AtanDown_exact : rdn q11EdgeS004G023082F00AtanRatio = q11EdgeS004G023082F00AtanDown := by
  have hBridge1 : q11EdgeS004G023082F00AtanRatio = N3.frac (248729160984499533499) (4000578182299501866004) := rfl
  have hInt2 : 0 < (4000578182299501866004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68360269992 : Int) * 4000578182299501866004 ≤ (248729160984499533499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3327289815056884716256 rfl
  have hInt4 : (248729160984499533499 : Int) * 1099511627776 < ((68360269992 : Int)+1) * 4000578182299501866004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673288367242617149747 rfl
  have hBridge5 : (rdn q11EdgeS004G023082F00AtanRatio) = N3.frac (68360269992) 1099511627776 := root129_rdn_cert (68360269992 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68360269992 : Int) * 137438953472 = (8545033749 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082F00AtanRatio) = q11EdgeS004G023082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082F00AtanUp_exact : rup q11EdgeS004G023082F00AtanRatio = q11EdgeS004G023082F00AtanUp := by
  have hBridge1 : q11EdgeS004G023082F00AtanRatio = N3.frac (248729160984499533499) (4000578182299501866004) := rfl
  have hInt2 : 0 < (4000578182299501866004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68360269993 : Int)-1) * 4000578182299501866004 < (248729160984499533499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3327289815056884716255 rfl
  have hInt4 : (248729160984499533499 : Int) * 1099511627776 ≤ (68360269993 : Int) * 4000578182299501866004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673288367242617149748 rfl
  have hBridge5 : (rup q11EdgeS004G023082F00AtanRatio) = N3.frac (68360269993) 1099511627776 := root129_rup_cert (68360269993 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082F00AtanUp = N3.frac (68360269993) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68360269993 : Int) * 1099511627776 = (68360269993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082F00AtanRatio) = q11EdgeS004G023082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082F00AtanH0 : Rat := ((132099881799385678060313079162778736804837613385493804429630659826273465478283170381328769664001165803869769156739 : Rat) / (55 * 2 ^ 370))
def q11EdgeS004G023082F00AtanH1 : Rat := ((6986115332927710665075841899642780701178187929910804271245687847378220321359318583467789743 : Rat) / (165 * 2 ^ 296))
def q11EdgeS004G023082F00AtanH2 : Rat := ((73935760369841383166334121317599281650508102566413583612867347774579 : Rat) / (55 * 2 ^ 222))
def q11EdgeS004G023082F00AtanH3 : Rat := ((3913168110423483424675064462456882304283930071 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G023082F00AtanH4 : Rat := ((207126966830320448447615 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G023082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082F00AtanP1 : Rat := ((73017601771548995001 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G023082F00AtanP2 : Rat := ((5331570168468514933155876889053122990001 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G023082F00AtanP3 : Rat := ((389298467378304409710912445477379709313639429036719721985001 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G023082F00AtanP4 : Rat := ((28425640461303388705972280873702608390934830087079035983700290025844646345980001 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G023082F00AtanP5 : Rat := ((2075572095304681106658981908544515646817473154079170177494997809571278261509536871394737707994975001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G023082F00AtanP6 : Rat := ((151553296703096742662710482797851914604937116565105246547510303589465924838293142312890905763595258391513765779668970001 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G023082F00AtanH6_exact : hsum (-q11EdgeS004G023082F00AtanDown ^ 2) 6 0 = q11EdgeS004G023082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge8 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (-73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082F00AtanH5_exact : hsum (-q11EdgeS004G023082F00AtanDown ^ 2) 5 1 = q11EdgeS004G023082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge8 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (-73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-73017601771548995001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH6)) = q11EdgeS004G023082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F00AtanDown ^ 2) 5 0 q11EdgeS004G023082F00AtanH6 q11EdgeS004G023082F00AtanH5 q11EdgeS004G023082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b057fc088c318104 : q11EdgeS004G023082F00AtanH4 = N3.frac (207126966830320448447615) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanH4_exact : hsum (-q11EdgeS004G023082F00AtanDown ^ 2) 4 2 = q11EdgeS004G023082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge8 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (-73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F00AtanH4 = N3.frac (207126966830320448447615) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b057fc088c318104
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-73017601771548995001 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-73017601771548995001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH5) = N3.frac (-73017601771548995001) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-73017601771548995001 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207126966830320448447615 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH5)) = N3.frac (207126966830320448447615) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207126966830320448447615 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207126966830320448447615 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH5)) = q11EdgeS004G023082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F00AtanDown ^ 2) 4 1 q11EdgeS004G023082F00AtanH5 q11EdgeS004G023082F00AtanH4 q11EdgeS004G023082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5adfeb175410f81a : q11EdgeS004G023082F00AtanH3 = N3.frac (3913168110423483424675064462456882304283930071) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanH3_exact : hsum (-q11EdgeS004G023082F00AtanDown ^ 2) 3 3 = q11EdgeS004G023082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge8 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (-73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F00AtanH3 = N3.frac (3913168110423483424675064462456882304283930071) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5adfeb175410f81a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F00AtanH4 = N3.frac (207126966830320448447615) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b057fc088c318104
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-73017601771548995001 : Int) * (207126966830320448447615 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1680434931129464033603136218461331538374735 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH4) = N3.frac (-1680434931129464033603136218461331538374735) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1680434931129464033603136218461331538374735 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3913168110423483424675064462456882304283930071 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH4)) = N3.frac (3913168110423483424675064462456882304283930071) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3913168110423483424675064462456882304283930071 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3913168110423483424675064462456882304283930071 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH4)) = q11EdgeS004G023082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F00AtanDown ^ 2) 3 2 q11EdgeS004G023082F00AtanH4 q11EdgeS004G023082F00AtanH3 q11EdgeS004G023082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1083a3488d0fb895 : q11EdgeS004G023082F00AtanH2 = N3.frac (73935760369841383166334121317599281650508102566413583612867347774579) (((55 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanH2_exact : hsum (-q11EdgeS004G023082F00AtanDown ^ 2) 2 4 = q11EdgeS004G023082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge8 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (-73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F00AtanH2 = N3.frac (73935760369841383166334121317599281650508102566413583612867347774579) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1083a3488d0fb895
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F00AtanH3 = N3.frac (3913168110423483424675064462456882304283930071) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5adfeb175410f81a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-73017601771548995001 : Int) * (3913168110423483424675064462456882304283930071 : Int) * (((11 * 2 ^ 222 : Nat) : Int) : Int) = (-40818592964575253800034034340940540398808919114598142033516082153 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH3) = N3.frac (-40818592964575253800034034340940540398808919114598142033516082153) (((11 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 222 : Nat) : Int) + (-40818592964575253800034034340940540398808919114598142033516082153 : Int) * 5) * (((55 * 2 ^ 222 : Nat) : Int) : Int) = (73935760369841383166334121317599281650508102566413583612867347774579 : Int) * 5 * ((11 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH3)) = N3.frac (73935760369841383166334121317599281650508102566413583612867347774579) (((55 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (73935760369841383166334121317599281650508102566413583612867347774579 : Int) * ((55 * 2 ^ 222 : Nat) : Int) = (73935760369841383166334121317599281650508102566413583612867347774579 : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH3)) = q11EdgeS004G023082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F00AtanDown ^ 2) 2 3 q11EdgeS004G023082F00AtanH3 q11EdgeS004G023082F00AtanH2 q11EdgeS004G023082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_df2574828786e905 : q11EdgeS004G023082F00AtanH1 = N3.frac (6986115332927710665075841899642780701178187929910804271245687847378220321359318583467789743) (((165 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanH1_exact : hsum (-q11EdgeS004G023082F00AtanDown ^ 2) 1 5 = q11EdgeS004G023082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge8 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (-73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F00AtanH1 = N3.frac (6986115332927710665075841899642780701178187929910804271245687847378220321359318583467789743) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_df2574828786e905
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F00AtanH2 = N3.frac (73935760369841383166334121317599281650508102566413583612867347774579) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1083a3488d0fb895
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-73017601771548995001 : Int) * (73935760369841383166334121317599281650508102566413583612867347774579 : Int) * (((55 * 2 ^ 296 : Nat) : Int) : Int) = (-5398611907361752157313384754818909145411557771950530105348315759155132192383781345879579 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH2) = N3.frac (-5398611907361752157313384754818909145411557771950530105348315759155132192383781345879579) (((55 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 296 : Nat) : Int) + (-5398611907361752157313384754818909145411557771950530105348315759155132192383781345879579 : Int) * 3) * (((165 * 2 ^ 296 : Nat) : Int) : Int) = (6986115332927710665075841899642780701178187929910804271245687847378220321359318583467789743 : Int) * 3 * ((55 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH2)) = N3.frac (6986115332927710665075841899642780701178187929910804271245687847378220321359318583467789743) (((165 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (6986115332927710665075841899642780701178187929910804271245687847378220321359318583467789743 : Int) * ((165 * 2 ^ 296 : Nat) : Int) = (6986115332927710665075841899642780701178187929910804271245687847378220321359318583467789743 : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH2)) = q11EdgeS004G023082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F00AtanDown ^ 2) 1 4 q11EdgeS004G023082F00AtanH2 q11EdgeS004G023082F00AtanH1 q11EdgeS004G023082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_419f43b9ea7d003c : q11EdgeS004G023082F00AtanH0 = N3.frac (132099881799385678060313079162778736804837613385493804429630659826273465478283170381328769664001165803869769156739) (((55 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanH0_exact : hsum (-q11EdgeS004G023082F00AtanDown ^ 2) 0 6 = q11EdgeS004G023082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge8 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (-73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082F00AtanH0 = N3.frac (132099881799385678060313079162778736804837613385493804429630659826273465478283170381328769664001165803869769156739) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_419f43b9ea7d003c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082F00AtanH1 = N3.frac (6986115332927710665075841899642780701178187929910804271245687847378220321359318583467789743) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_df2574828786e905
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-73017601771548995001 : Int) * (6986115332927710665075841899642780701178187929910804271245687847378220321359318583467789743 : Int) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (-170036462436609334422468048396724576960827769022770688603967690420546816171577154546757925029007550888808691581 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH1) = N3.frac (-170036462436609334422468048396724576960827769022770688603967690420546816171577154546757925029007550888808691581) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 370 : Nat) : Int) + (-170036462436609334422468048396724576960827769022770688603967690420546816171577154546757925029007550888808691581 : Int) * 1) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (132099881799385678060313079162778736804837613385493804429630659826273465478283170381328769664001165803869769156739 : Int) * 1 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH1)) = N3.frac (132099881799385678060313079162778736804837613385493804429630659826273465478283170381328769664001165803869769156739) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (132099881799385678060313079162778736804837613385493804429630659826273465478283170381328769664001165803869769156739 : Int) * ((55 * 2 ^ 370 : Nat) : Int) = (132099881799385678060313079162778736804837613385493804429630659826273465478283170381328769664001165803869769156739 : Int) * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082F00AtanDown ^ 2)) * q11EdgeS004G023082F00AtanH1)) = q11EdgeS004G023082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082F00AtanDown ^ 2) 0 5 q11EdgeS004G023082F00AtanH1 q11EdgeS004G023082F00AtanH0 q11EdgeS004G023082F00AtanH1_exact hBridge33
theorem q11EdgeS004G023082F00AtanP0_exact : (q11EdgeS004G023082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G023082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_52c57bf0eb2f201f : q11EdgeS004G023082F00AtanP1 = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanP1_exact : (q11EdgeS004G023082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G023082F00AtanP1 = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_52c57bf0eb2f201f
  have hBridge2 : q11EdgeS004G023082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge10 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (73017601771548995001 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F00AtanP0 * (q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73017601771548995001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (73017601771548995001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F00AtanP0 * (q11EdgeS004G023082F00AtanDown ^ 2)) = q11EdgeS004G023082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00AtanDown ^ 2) 0 q11EdgeS004G023082F00AtanP0 q11EdgeS004G023082F00AtanP1 q11EdgeS004G023082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_818ea4ffa3a97871 : q11EdgeS004G023082F00AtanP2 = N3.frac (5331570168468514933155876889053122990001) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanP2_exact : (q11EdgeS004G023082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G023082F00AtanP2 = N3.frac (5331570168468514933155876889053122990001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_818ea4ffa3a97871
  have hBridge2 : q11EdgeS004G023082F00AtanP1 = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_52c57bf0eb2f201f
  have hBridge3 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge10 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73017601771548995001 : Int) * (73017601771548995001 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (5331570168468514933155876889053122990001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F00AtanP1 * (q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (5331570168468514933155876889053122990001) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5331570168468514933155876889053122990001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (5331570168468514933155876889053122990001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F00AtanP1 * (q11EdgeS004G023082F00AtanDown ^ 2)) = q11EdgeS004G023082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00AtanDown ^ 2) 1 q11EdgeS004G023082F00AtanP1 q11EdgeS004G023082F00AtanP2 q11EdgeS004G023082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f09fe14c9794e5f7 : q11EdgeS004G023082F00AtanP3 = N3.frac (389298467378304409710912445477379709313639429036719721985001) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanP3_exact : (q11EdgeS004G023082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G023082F00AtanP3 = N3.frac (389298467378304409710912445477379709313639429036719721985001) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f09fe14c9794e5f7
  have hBridge2 : q11EdgeS004G023082F00AtanP2 = N3.frac (5331570168468514933155876889053122990001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_818ea4ffa3a97871
  have hBridge3 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge10 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5331570168468514933155876889053122990001 : Int) * (73017601771548995001 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (389298467378304409710912445477379709313639429036719721985001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F00AtanP2 * (q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (389298467378304409710912445477379709313639429036719721985001) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (389298467378304409710912445477379709313639429036719721985001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (389298467378304409710912445477379709313639429036719721985001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F00AtanP2 * (q11EdgeS004G023082F00AtanDown ^ 2)) = q11EdgeS004G023082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00AtanDown ^ 2) 2 q11EdgeS004G023082F00AtanP2 q11EdgeS004G023082F00AtanP3 q11EdgeS004G023082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4fcbe35adf8a2757 : q11EdgeS004G023082F00AtanP4 = N3.frac (28425640461303388705972280873702608390934830087079035983700290025844646345980001) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanP4_exact : (q11EdgeS004G023082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G023082F00AtanP4 = N3.frac (28425640461303388705972280873702608390934830087079035983700290025844646345980001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4fcbe35adf8a2757
  have hBridge2 : q11EdgeS004G023082F00AtanP3 = N3.frac (389298467378304409710912445477379709313639429036719721985001) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f09fe14c9794e5f7
  have hBridge3 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge10 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (389298467378304409710912445477379709313639429036719721985001 : Int) * (73017601771548995001 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (28425640461303388705972280873702608390934830087079035983700290025844646345980001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F00AtanP3 * (q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (28425640461303388705972280873702608390934830087079035983700290025844646345980001) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28425640461303388705972280873702608390934830087079035983700290025844646345980001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (28425640461303388705972280873702608390934830087079035983700290025844646345980001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F00AtanP3 * (q11EdgeS004G023082F00AtanDown ^ 2)) = q11EdgeS004G023082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00AtanDown ^ 2) 3 q11EdgeS004G023082F00AtanP3 q11EdgeS004G023082F00AtanP4 q11EdgeS004G023082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d5fe70f4d12db95a : q11EdgeS004G023082F00AtanP5 = N3.frac (2075572095304681106658981908544515646817473154079170177494997809571278261509536871394737707994975001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanP5_exact : (q11EdgeS004G023082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G023082F00AtanP5 = N3.frac (2075572095304681106658981908544515646817473154079170177494997809571278261509536871394737707994975001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d5fe70f4d12db95a
  have hBridge2 : q11EdgeS004G023082F00AtanP4 = N3.frac (28425640461303388705972280873702608390934830087079035983700290025844646345980001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4fcbe35adf8a2757
  have hBridge3 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge10 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28425640461303388705972280873702608390934830087079035983700290025844646345980001 : Int) * (73017601771548995001 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (2075572095304681106658981908544515646817473154079170177494997809571278261509536871394737707994975001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F00AtanP4 * (q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (2075572095304681106658981908544515646817473154079170177494997809571278261509536871394737707994975001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2075572095304681106658981908544515646817473154079170177494997809571278261509536871394737707994975001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (2075572095304681106658981908544515646817473154079170177494997809571278261509536871394737707994975001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F00AtanP4 * (q11EdgeS004G023082F00AtanDown ^ 2)) = q11EdgeS004G023082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00AtanDown ^ 2) 4 q11EdgeS004G023082F00AtanP4 q11EdgeS004G023082F00AtanP5 q11EdgeS004G023082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41f6433647db6e24 : q11EdgeS004G023082F00AtanP6 = N3.frac (151553296703096742662710482797851914604937116565105246547510303589465924838293142312890905763595258391513765779668970001) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanP6_exact : (q11EdgeS004G023082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G023082F00AtanP6 = N3.frac (151553296703096742662710482797851914604937116565105246547510303589465924838293142312890905763595258391513765779668970001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_41f6433647db6e24
  have hBridge2 : q11EdgeS004G023082F00AtanP5 = N3.frac (2075572095304681106658981908544515646817473154079170177494997809571278261509536871394737707994975001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d5fe70f4d12db95a
  have hBridge3 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8545033749 : Int) * (8545033749 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (73017601771548995001 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082F00AtanDown ^ 2) = (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanDown) := pow_two q11EdgeS004G023082F00AtanDown
  have hBridge10 : (q11EdgeS004G023082F00AtanDown ^ 2) = N3.frac (73017601771548995001) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2075572095304681106658981908544515646817473154079170177494997809571278261509536871394737707994975001 : Int) * (73017601771548995001 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (151553296703096742662710482797851914604937116565105246547510303589465924838293142312890905763595258391513765779668970001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082F00AtanP5 * (q11EdgeS004G023082F00AtanDown ^ 2)) = N3.frac (151553296703096742662710482797851914604937116565105246547510303589465924838293142312890905763595258391513765779668970001) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151553296703096742662710482797851914604937116565105246547510303589465924838293142312890905763595258391513765779668970001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (151553296703096742662710482797851914604937116565105246547510303589465924838293142312890905763595258391513765779668970001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082F00AtanP5 * (q11EdgeS004G023082F00AtanDown ^ 2)) = q11EdgeS004G023082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082F00AtanDown ^ 2) 5 q11EdgeS004G023082F00AtanP5 q11EdgeS004G023082F00AtanP6 q11EdgeS004G023082F00AtanP5_exact hBridge19
def q11EdgeS004G023082F00AtanSeries : QI := ⟨((277191075022208953501755021808690561905709725888696102885603316882247170362271531069792872041682359896900065695985432259762674591600278633630851917 : Rat) / (715 * 2 ^ 481)), ((277191075026269171641333874442799300495046051827453196803720570482442430420297504037677354912361803299644304923995842662461893458692019799907703987 : Rat) / (715 * 2 ^ 481))⟩
def q11EdgeS004G023082F00AtanShifted : QI := ⟨((130729716270536545233143416957090196864627972503384165064812607825765967287300559765265715818608270365378682565204207410448422639999827184809429257393735141285821 : Rat) / (68187713623046875 * 2 ^ 481)), ((130729716270923757809867188385008867172844801232628926489121217243511278790661609595932548365195639623905323903816954358711240393801074219622149869008226079088707 : Rat) / (68187713623046875 * 2 ^ 481))⟩
def q11EdgeS004G023082F00AtanPositive : QI := ⟨((538005077687694918367010745676390045243339349288242778197231660276135874145084374590606781867771797922209744249928183047949372107946791318328050864051293154303933 : Rat) / (68187713623046875 * 2 ^ 481)), ((538005077688082130945863166065829801715494549694220665221029717928444492812508207878202001859099588874906401747303286524856061413025013732484038251379410118254659 : Rat) / (68187713623046875 * 2 ^ 481))⟩
def q11EdgeS004G023082F00AtanValue : QI := ⟨((1389479546447 : Rat) / 1099511627776), ((1389479546449 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_707c8d98732ceb77 : q11EdgeS004G023082F00AtanSeries.lo = N3.frac (277191075022208953501755021808690561905709725888696102885603316882247170362271531069792872041682359896900065695985432259762674591600278633630851917) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_013d61650e648274 : q11EdgeS004G023082F00AtanSeries.hi = N3.frac (277191075026269171641333874442799300495046051827453196803720570482442430420297504037677354912361803299644304923995842662461893458692019799907703987) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanSeries_exact : atser q11EdgeS004G023082F00AtanRatio = q11EdgeS004G023082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082F00AtanRatio q11EdgeS004G023082F00AtanDown q11EdgeS004G023082F00AtanUp q11EdgeS004G023082F00AtanH0 q11EdgeS004G023082F00AtanP6 q11EdgeS004G023082F00AtanSeries
    q11EdgeS004G023082F00AtanDown_exact q11EdgeS004G023082F00AtanUp_exact q11EdgeS004G023082F00AtanH0_exact q11EdgeS004G023082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F00AtanDown = N3.frac (8545033749) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G023082F00AtanUp = N3.frac (68360269993) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082F00AtanH0 = N3.frac (132099881799385678060313079162778736804837613385493804429630659826273465478283170381328769664001165803869769156739) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_419f43b9ea7d003c
  have hBridge7 : q11EdgeS004G023082F00AtanP6 = N3.frac (151553296703096742662710482797851914604937116565105246547510303589465924838293142312890905763595258391513765779668970001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_41f6433647db6e24
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (8545033749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8545033749 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G023082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (8545033749 : Int) * (132099881799385678060313079162778736804837613385493804429630659826273465478283170381328769664001165803869769156739 : Int) * (((55 * 2 ^ 407 : Nat) : Int) : Int) = (1128797948214661466492624118952052970616925832843658705881599683820645239415116117487171536243537352169411892245174025784511 : Int) * 137438953472 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanH0) = N3.frac (1128797948214661466492624118952052970616925832843658705881599683820645239415116117487171536243537352169411892245174025784511) (((55 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8545033749 : Int) * (151553296703096742662710482797851914604937116565105246547510303589465924838293142312890905763595258391513765779668970001 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1295028035100172098864829199323728555003453663071571287485441276097222168628712268618912707505100098531860583785352646706613563749 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanP6) = N3.frac (1295028035100172098864829199323728555003453663071571287485441276097222168628712268618912707505100098531860583785352646706613563749) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1295028035100172098864829199323728555003453663071571287485441276097222168628712268618912707505100098531860583785352646706613563749 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1295028035100172098864829199323728555003453663071571287485441276097222168628712268618912707505100098531860583785352646706613563749 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanP6) / (13 : Rat)) = N3.frac (1295028035100172098864829199323728555003453663071571287485441276097222168628712268618912707505100098531860583785352646706613563749) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((1128797948214661466492624118952052970616925832843658705881599683820645239415116117487171536243537352169411892245174025784511 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1295028035100172098864829199323728555003453663071571287485441276097222168628712268618912707505100098531860583785352646706613563749 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (277191075022208953501755021808690561905709725888696102885603316882247170362271531069792872041682359896900065695985432259762674591600278633630851917 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanH0) - ((q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanP6) / (13 : Rat))) = N3.frac (277191075022208953501755021808690561905709725888696102885603316882247170362271531069792872041682359896900065695985432259762674591600278633630851917) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((1128797948214661466492624118952052970616925832843658705881599683820645239415116117487171536243537352169411892245174025784511 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1295028035100172098864829199323728555003453663071571287485441276097222168628712268618912707505100098531860583785352646706613563749 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (277191075022209095954838882827621437036921651498837153265506254755088793760811901764231421200031907977297891256996270764426890980391416361122864307 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanH0) + ((q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanP6) / (13 : Rat))) = N3.frac (277191075022209095954838882827621437036921651498837153265506254755088793760811901764231421200031907977297891256996270764426890980391416361122864307) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68360269993 : Int) * 137438953472 - (8545033749 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G023082F00AtanUp - q11EdgeS004G023082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((277191075022209095954838882827621437036921651498837153265506254755088793760811901764231421200031907977297891256996270764426890980391416361122864307 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 481 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (277191075026269171641333874442799300495046051827453196803720570482442430420297504037677354912361803299644304923995842662461893458692019799907703987 : Int) * ((715 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanH0) + ((q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G023082F00AtanUp - q11EdgeS004G023082F00AtanDown)) = N3.frac (277191075026269171641333874442799300495046051827453196803720570482442430420297504037677354912361803299644304923995842662461893458692019799907703987) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G023082F00AtanSeries.lo = N3.frac (277191075022208953501755021808690561905709725888696102885603316882247170362271531069792872041682359896900065695985432259762674591600278633630851917) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_707c8d98732ceb77
  have hBridge52 : q11EdgeS004G023082F00AtanSeries.hi = N3.frac (277191075026269171641333874442799300495046051827453196803720570482442430420297504037677354912361803299644304923995842662461893458692019799907703987) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_013d61650e648274
  have hInt53 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (277191075022208953501755021808690561905709725888696102885603316882247170362271531069792872041682359896900065695985432259762674591600278633630851917 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (277191075022208953501755021808690561905709725888696102885603316882247170362271531069792872041682359896900065695985432259762674591600278633630851917 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanH0) - ((q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanP6) / (13 : Rat))) = q11EdgeS004G023082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (277191075026269171641333874442799300495046051827453196803720570482442430420297504037677354912361803299644304923995842662461893458692019799907703987 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (277191075026269171641333874442799300495046051827453196803720570482442430420297504037677354912361803299644304923995842662461893458692019799907703987 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanH0) + ((q11EdgeS004G023082F00AtanDown * q11EdgeS004G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G023082F00AtanUp - q11EdgeS004G023082F00AtanDown)) = q11EdgeS004G023082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1e87b8267b60cf6a : q11EdgeS004G023082F00AtanShifted.lo = N3.frac (130729716270536545233143416957090196864627972503384165064812607825765967287300559765265715818608270365378682565204207410448422639999827184809429257393735141285821) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df188ebd22346471 : q11EdgeS004G023082F00AtanShifted.hi = N3.frac (130729716270923757809867188385008867172844801232628926489121217243511278790661609595932548365195639623905323903816954358711240393801074219622149869008226079088707) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanShifted_exact : atanS q11EdgeS004G023082F00AtanReduced = q11EdgeS004G023082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082F00AtanReduced q11EdgeS004G023082F00AtanRatio q11EdgeS004G023082F00AtanIndex q11EdgeS004G023082F00AtanSeries q11EdgeS004G023082F00AtanShifted
    q11EdgeS004G023082F00AtanIndex_exact q11EdgeS004G023082F00AtanRatio_exact q11EdgeS004G023082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082F00AtanSeries.lo = N3.frac (277191075022208953501755021808690561905709725888696102885603316882247170362271531069792872041682359896900065695985432259762674591600278633630851917) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_707c8d98732ceb77
  have hBridge9 : q11EdgeS004G023082F00AtanSeries.hi = N3.frac (277191075026269171641333874442799300495046051827453196803720570482442430420297504037677354912361803299644304923995842662461893458692019799907703987) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_013d61650e648274
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (277191075022208953501755021808690561905709725888696102885603316882247170362271531069792872041682359896900065695985432259762674591600278633630851917 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (130729716270536545233143416957090196864627972503384165064812607825765967287300559765265715818608270365378682565204207410448422639999827184809429257393735141285821 : Int) * 1000000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G023082F00AtanSeries.lo) = N3.frac (130729716270536545233143416957090196864627972503384165064812607825765967287300559765265715818608270365378682565204207410448422639999827184809429257393735141285821) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (277191075026269171641333874442799300495046051827453196803720570482442430420297504037677354912361803299644304923995842662461893458692019799907703987 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (130729716270923757809867188385008867172844801232628926489121217243511278790661609595932548365195639623905323903816954358711240393801074219622149869008226079088707 : Int) * 1000000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G023082F00AtanSeries.hi) = N3.frac (130729716270923757809867188385008867172844801232628926489121217243511278790661609595932548365195639623905323903816954358711240393801074219622149869008226079088707) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082F00AtanShifted.lo = N3.frac (130729716270536545233143416957090196864627972503384165064812607825765967287300559765265715818608270365378682565204207410448422639999827184809429257393735141285821) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e87b8267b60cf6a
  have hBridge21 : q11EdgeS004G023082F00AtanShifted.hi = N3.frac (130729716270923757809867188385008867172844801232628926489121217243511278790661609595932548365195639623905323903816954358711240393801074219622149869008226079088707) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_df188ebd22346471
  have hInt22 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (130729716270536545233143416957090196864627972503384165064812607825765967287300559765265715818608270365378682565204207410448422639999827184809429257393735141285821 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (130729716270536545233143416957090196864627972503384165064812607825765967287300559765265715818608270365378682565204207410448422639999827184809429257393735141285821 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G023082F00AtanSeries.lo) = q11EdgeS004G023082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (130729716270923757809867188385008867172844801232628926489121217243511278790661609595932548365195639623905323903816954358711240393801074219622149869008226079088707 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (130729716270923757809867188385008867172844801232628926489121217243511278790661609595932548365195639623905323903816954358711240393801074219622149869008226079088707 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G023082F00AtanSeries.hi) = q11EdgeS004G023082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5918c198125d45fa : q11EdgeS004G023082F00AtanPositive.lo = N3.frac (538005077687694918367010745676390045243339349288242778197231660276135874145084374590606781867771797922209744249928183047949372107946791318328050864051293154303933) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_194d5003be34a5af : q11EdgeS004G023082F00AtanPositive.hi = N3.frac (538005077688082130945863166065829801715494549694220665221029717928444492812508207878202001859099588874906401747303286524856061413025013732484038251379410118254659) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082F00AtanPositive_exact : atanP q11EdgeS004G023082F00AtanMagnitude = q11EdgeS004G023082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082F00AtanMagnitude q11EdgeS004G023082F00AtanReduced q11EdgeS004G023082F00AtanShifted q11EdgeS004G023082F00AtanPositive
    q11EdgeS004G023082F00AtanReduced_exact q11EdgeS004G023082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F00AtanMagnitude = N3.frac (926681386365500466501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (1 : Int) * 293852636837500000000 < (926681386365500466501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632828749528000466500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082F00AtanShifted.lo = N3.frac (130729716270536545233143416957090196864627972503384165064812607825765967287300559765265715818608270365378682565204207410448422639999827184809429257393735141285821) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1e87b8267b60cf6a
  have hBridge24 : q11EdgeS004G023082F00AtanShifted.hi = N3.frac (130729716270923757809867188385008867172844801232628926489121217243511278790661609595932548365195639623905323903816954358711240393801074219622149869008226079088707) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_df188ebd22346471
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) - (130729716270923757809867188385008867172844801232628926489121217243511278790661609595932548365195639623905323903816954358711240393801074219622149869008226079088707 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (538005077687694918367010745676390045243339349288242778197231660276135874145084374590606781867771797922209744249928183047949372107946791318328050864051293154303933 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082F00AtanShifted.hi) = N3.frac (538005077687694918367010745676390045243339349288242778197231660276135874145084374590606781867771797922209744249928183047949372107946791318328050864051293154303933) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) - (130729716270536545233143416957090196864627972503384165064812607825765967287300559765265715818608270365378682565204207410448422639999827184809429257393735141285821 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (538005077688082130945863166065829801715494549694220665221029717928444492812508207878202001859099588874906401747303286524856061413025013732484038251379410118254659 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082F00AtanShifted.lo) = N3.frac (538005077688082130945863166065829801715494549694220665221029717928444492812508207878202001859099588874906401747303286524856061413025013732484038251379410118254659) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082F00AtanPositive.lo = N3.frac (538005077687694918367010745676390045243339349288242778197231660276135874145084374590606781867771797922209744249928183047949372107946791318328050864051293154303933) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5918c198125d45fa
  have hBridge46 : q11EdgeS004G023082F00AtanPositive.hi = N3.frac (538005077688082130945863166065829801715494549694220665221029717928444492812508207878202001859099588874906401747303286524856061413025013732484038251379410118254659) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_194d5003be34a5af
  have hInt47 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (538005077687694918367010745676390045243339349288242778197231660276135874145084374590606781867771797922209744249928183047949372107946791318328050864051293154303933 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (538005077687694918367010745676390045243339349288242778197231660276135874145084374590606781867771797922209744249928183047949372107946791318328050864051293154303933 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082F00AtanShifted.hi) = q11EdgeS004G023082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (538005077688082130945863166065829801715494549694220665221029717928444492812508207878202001859099588874906401747303286524856061413025013732484038251379410118254659 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (538005077688082130945863166065829801715494549694220665221029717928444492812508207878202001859099588874906401747303286524856061413025013732484038251379410118254659 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082F00AtanShifted.lo) = q11EdgeS004G023082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082F00AtanValue_exact : atanI q11EdgeS004G023082F00AtanArgument = q11EdgeS004G023082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082F00AtanArgument q11EdgeS004G023082F00AtanMagnitude q11EdgeS004G023082F00AtanPositive q11EdgeS004G023082F00AtanValue
    q11EdgeS004G023082F00AtanMagnitude_exact q11EdgeS004G023082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F00AtanArgument = N3.frac (926681386365500466501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (0 : Int) * 293852636837500000000 ≤ (926681386365500466501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 926681386365500466501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082F00AtanPositive.lo = N3.frac (538005077687694918367010745676390045243339349288242778197231660276135874145084374590606781867771797922209744249928183047949372107946791318328050864051293154303933) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5918c198125d45fa
  have hBridge10 : q11EdgeS004G023082F00AtanPositive.hi = N3.frac (538005077688082130945863166065829801715494549694220665221029717928444492812508207878202001859099588874906401747303286524856061413025013732484038251379410118254659) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_194d5003be34a5af
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1389479546447 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) ≤ (538005077687694918367010745676390045243339349288242778197231660276135874145084374590606781867771797922209744249928183047949372107946791318328050864051293154303933 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 311506199816271828560320649129632413206662588254270454131083333208310842406317054222672272155769112235581961375284736867075793675923034549464618046482913068843008 rfl
  have hInt13 : (538005077687694918367010745676390045243339349288242778197231660276135874145084374590606781867771797922209744249928183047949372107946791318328050864051293154303933 : Int) * 1099511627776 < ((1389479546447 : Int)+1) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114223592487945404227353686216992706691227058658390978681473358177366646541767284611330959596702193493192348880110339001577561466802170680103381953517086931156991 rfl
  have hBridge14 : (rdn q11EdgeS004G023082F00AtanPositive.lo) = N3.frac (1389479546447) 1099511627776 := root129_rdn_cert (1389479546447 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1389479546449 : Int)-1) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) < (538005077688082130945863166065829801715494549694220665221029717928444492812508207878202001859099588874906401747303286524856061413025013732484038251379410118254659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 311521140381422092243004793171402910589015543938839440515468997155872275999706596650305074389045508200062122270000844088069028130415946737559896492864769185808383 rfl
  have hInt17 : (538005077688082130945863166065829801715494549694220665221029717928444492812508207878202001859099588874906401747303286524856061413025013732484038251379410118254659 : Int) * 1099511627776 ≤ (1389479546449 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 114208651922795140544669542175222209308874102973821992297087694229805212948377742183698157363425797528712187985394231780584327012309258492008103507135230814191616 rfl
  have hBridge18 : (rup q11EdgeS004G023082F00AtanPositive.hi) = N3.frac (1389479546449) 1099511627776 := root129_rup_cert (1389479546449 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082F00AtanValue.lo = N3.frac (1389479546447) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G023082F00AtanValue.hi = N3.frac (1389479546449) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1389479546447 : Int) * 1099511627776 = (1389479546447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082F00AtanPositive.lo) = q11EdgeS004G023082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1389479546449 : Int) * 1099511627776 = (1389479546449 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082F00AtanPositive.hi) = q11EdgeS004G023082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082F00 : EV := ⟨⟨((1059726058887 : Rat) / 1099511627776), ((264931514723 : Rat) / 274877906944)⟩, ⟨((269131707711 : Rat) / 274877906944), ((1076526830845 : Rat) / 1099511627776)⟩, ⟨((1389479546447 : Rat) / 1099511627776), ((1389479546449 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G023082F00AtU_exact : edge q11EdgeS004G023082F00U q11EdgeS004G023082Y = q11EdgeS004G023082F00 := by
  refine q11Edge082_exact q11EdgeS004G023082F00U q11EdgeS004G023082Y q11EdgeS004G023082F00LogArgument q11EdgeS004G023082F00AtanArgument q11EdgeS004G023082F00LogValue q11EdgeS004G023082F00AtanValue q11EdgeS004G023082F00
    q11EdgeS004G023082F00LogArgument_exact q11EdgeS004G023082F00AtanArgument_exact q11EdgeS004G023082F00LogValue_exact q11EdgeS004G023082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082F00U = N3.frac (926681386365500466501) (365191213166096245000) := rfl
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
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (926681386365500466501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 926681386365500466501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082F00LogValue.lo = N3.frac (269131707711) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G023082F00LogValue.hi = N3.frac (1076526830845) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (269131707711 : Int) * (274877906944 : Int) = (269131707711 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.lo) = N3.frac (269131707711) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1076526830845 : Int) * (1099511627776 : Int) = (1076526830845 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.hi) = N3.frac (1076526830845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082F00AtanValue.lo = N3.frac (1389479546447) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G023082F00AtanValue.hi = N3.frac (1389479546449) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((269131707711 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-5746199233 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.lo) - (1 : Rat)) = N3.frac (-5746199233) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (100382996309436671248857825280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (926681386365500466501 : Int) * (-5746199233 : Int) * (100382996309436671248857825280000 : Int) = (-5324895871568815438269188393733 : Int) * 365191213166096245000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.lo) - (1 : Rat))) = N3.frac (-5324895871568815438269188393733) (100382996309436671248857825280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (1389479546447 : Int) * (2509574907735916781221445632 : Int) = (2551888928470153152758515625 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082F00AtanValue.lo) = N3.frac (2551888928470153152758515625) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (100382996309436671248857825280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (100382996309436671248857825280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5324895871568815438269188393733 : Int) * 2509574907735916781221445632 + (2551888928470153152758515625 : Int) * 100382996309436671248857825280000) * (100382996309436671248857825280000 : Int) = (96750661267237310672071436606267 : Int) * 100382996309436671248857825280000 * 2509574907735916781221445632 := rfl
  have hBridge57 : ((q11EdgeS004G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F00AtanValue.lo)) = N3.frac (96750661267237310672071436606267) (100382996309436671248857825280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1076526830845 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-22984796931 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.hi) - (1 : Rat)) = N3.frac (-22984796931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (926681386365500466501 : Int) * (-22984796931 : Int) * (401531985237746684995431301120000 : Int) = (-21299583485348580366711253108431 : Int) * 365191213166096245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.hi) - (1 : Rat))) = N3.frac (-21299583485348580366711253108431) (401531985237746684995431301120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (1389479546449 : Int) * (2509574907735916781221445632 : Int) = (2551888928473826310718984375 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082F00AtanValue.hi) = N3.frac (2551888928473826310718984375) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-21299583485348580366711253108431 : Int) * 2509574907735916781221445632 + (2551888928473826310718984375 : Int) * 401531985237746684995431301120000) * (401531985237746684995431301120000 : Int) = (387002645070463629348326246891569 : Int) * 401531985237746684995431301120000 * 2509574907735916781221445632 := rfl
  have hBridge77 : ((q11EdgeS004G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F00AtanValue.hi)) = N3.frac (387002645070463629348326246891569) (401531985237746684995431301120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (100382996309436671248857825280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1059726058887 : Int) * 100382996309436671248857825280000 ≤ (96750661267237310672071436606267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76900845865514220547385109512192 rfl
  have hInt80 : (96750661267237310672071436606267 : Int) * 1099511627776 < ((1059726058887 : Int)+1) * 100382996309436671248857825280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23482150443922450701472715767807 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F00AtanValue.lo))) = N3.frac (1059726058887) 1099511627776 := root129_rdn_cert (1059726058887 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (401531985237746684995431301120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1059726058892 : Int)-1) * 401531985237746684995431301120000 < (387002645070463629348326246891569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366561184174460744216017102700543 rfl
  have hInt84 : (387002645070463629348326246891569 : Int) * 1099511627776 ≤ (1059726058892 : Int) * 401531985237746684995431301120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34970801063285940779414198419456 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F00AtanValue.hi))) = N3.frac (1059726058892) 1099511627776 := root129_rup_cert (1059726058892 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082F00.g.lo = N3.frac (1059726058887) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1059726058887 : Int) * 1099511627776 = (1059726058887 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F00AtanValue.lo))) = q11EdgeS004G023082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082F00.g.hi = N3.frac (264931514723) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1059726058892 : Int) * 274877906944 = (264931514723 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082F00AtanValue.hi))) = q11EdgeS004G023082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082F00.l.lo = N3.frac (269131707711) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (269131707711 : Int) * 274877906944 = (269131707711 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.lo) = q11EdgeS004G023082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082F00.l.hi = N3.frac (1076526830845) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1076526830845 : Int) * 1099511627776 = (1076526830845 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082F00LogValue.hi) = q11EdgeS004G023082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082F00.a.lo = N3.frac (1389479546447) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1389479546447 : Int) * 1099511627776 = (1389479546447 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G023082F00AtanValue.lo = q11EdgeS004G023082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082F00.a.hi = N3.frac (1389479546449) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1389479546449 : Int) * 1099511627776 = (1389479546449 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G023082F00AtanValue.hi = q11EdgeS004G023082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082F00_exact : edge (q11EdgeS004G023082X + frequencyEdge 0) q11EdgeS004G023082Y = q11EdgeS004G023082F00 := by
  rw [q11EdgeS004G023082F00U_exact]
  exact q11EdgeS004G023082F00AtU_exact

end Li2Lean.P0.Q11Data
end
