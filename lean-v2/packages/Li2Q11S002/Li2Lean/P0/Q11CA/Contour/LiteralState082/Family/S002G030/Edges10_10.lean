/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G030.Coordinates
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
def q11EdgeS002G030082F01U : Rat := ((1223794437244737854581 : Rat) / 314755472843930845000)
def q11EdgeS002G030082F01LogArgument : Rat := ((1501369051237682664061638399258910702685561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082F01AtanArgument : Rat := ((1223794437244737854581 : Rat) / 60796600287500000000)
theorem q11EdgeS002G030082F01U_exact : q11EdgeS002G030082X + frequencyEdge 1 = q11EdgeS002G030082F01U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 2 + (3 : Int) * 314755472843930845000) * (314755472843930845000 : Int) = (1223794437244737854581 : Int) * 314755472843930845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G030082X + frequencyEdge 1) = N3.frac (1223794437244737854581) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082F01U = N3.frac (1223794437244737854581) (314755472843930845000) := rfl
  have hInt9 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1223794437244737854581 : Int) * 314755472843930845000 = (1223794437244737854581 : Int) * 314755472843930845000 := rfl
  have hBridge12 : (q11EdgeS002G030082X + frequencyEdge 1) = q11EdgeS002G030082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082F01LogArgument_exact : q11EdgeS002G030082F01U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082F01LogArgument := by
  have hBridge1 : q11EdgeS002G030082F01U = N3.frac (1223794437244737854581) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1223794437244737854581 : Int) * (1223794437244737854581 : Int) * (99071007685206487618886951142414025000000 : Int) = (1497672824631164618978982149258910702685561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082F01U * q11EdgeS002G030082F01U) = N3.frac (1497672824631164618978982149258910702685561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01U ^ 2) = (q11EdgeS002G030082F01U * q11EdgeS002G030082F01U) := pow_two q11EdgeS002G030082F01U
  have hBridge8 : (q11EdgeS002G030082F01U ^ 2) = N3.frac (1497672824631164618978982149258910702685561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1497672824631164618978982149258910702685561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (1501369051237682664061638399258910702685561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082F01U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (1501369051237682664061638399258910702685561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082F01LogArgument = N3.frac (1501369051237682664061638399258910702685561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1501369051237682664061638399258910702685561 : Int) * 99071007685206487618886951142414025000000 = (1501369051237682664061638399258910702685561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082F01U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082F01AtanArgument_exact : q11EdgeS002G030082F01U / q11EdgeS002G030082Y = q11EdgeS002G030082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G030082F01U = N3.frac (1223794437244737854581) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1223794437244737854581 : Int) * 62951094568786169 * (60796600287500000000 : Int) = (1223794437244737854581 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082F01U / q11EdgeS002G030082Y) = N3.frac (1223794437244737854581) (60796600287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082F01AtanArgument = N3.frac (1223794437244737854581) (60796600287500000000) := rfl
  have hInt10 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223794437244737854581 : Int) * 60796600287500000000 = (1223794437244737854581 : Int) * 60796600287500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082F01U / q11EdgeS002G030082Y) = q11EdgeS002G030082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082F01LogK : Int := 4
def q11EdgeS002G030082F01LogDown : Rat := ((520703776005 : Rat) / 549755813888)
def q11EdgeS002G030082F01LogUp : Rat := ((1041407552011 : Rat) / 1099511627776)
def q11EdgeS002G030082F01LogY : Rat := ((-29052037883 : Rat) / 1070459589893)
theorem q11EdgeS002G030082F01LogK_exact : logRed q11EdgeS002G030082F01LogArgument = q11EdgeS002G030082F01LogK := by
  have hBridge1 : q11EdgeS002G030082F01LogArgument = N3.frac (1501369051237682664061638399258910702685561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5536774008195340424296365754163134572041 : Int) * 1501369051237682664061638399258910702685561 + (-83906900049054183959404446265376851961325 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082F01LogArgument.num = (1501369051237682664061638399258910702685561 : Int) ∧ q11EdgeS002G030082F01LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (5536774008195340424296365754163134572041) (-83906900049054183959404446265376851961325) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1501369051237682664061638399258910702685561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1501369051237682664061638399258910702685561 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1501369051237682664061638399258910702685561 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99071007685206487618886951142414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99071007685206487618886951142414025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99071007685206487618886951142414025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1585136122963303801902191218278624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501369051237682664061638399258910702685561 : Int) * 1 * (1585136122963303801902191218278624400000000 : Int) = (1501369051237682664061638399258910702685561 : Int) * 99071007685206487618886951142414025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082F01LogArgument / pow2z (4 : Int)) = N3.frac (1501369051237682664061638399258910702685561) (1585136122963303801902191218278624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1585136122963303801902191218278624400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1585136122963303801902191218278624399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1501369051237682664061638399258910702685561 : Int) * 3 ≤ (4 : Int) * 1585136122963303801902191218278624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1836437338140167215423849675337765491943317 rfl
  have hBridge42 : (q11EdgeS002G030082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1585136122963303801902191218278624400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1585136122963303801902191218278624399999999 rfl
  have hInt45 : (2 : Int) * 1585136122963303801902191218278624400000000 ≤ (1501369051237682664061638399258910702685561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1333834907786440388380532761219483308056683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G030082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G030082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1501369051237682664061638399258910702685561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G030082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G030082F01LogDown_exact : rdn (q11EdgeS002G030082F01LogArgument / pow2z q11EdgeS002G030082F01LogK) = q11EdgeS002G030082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G030082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F01LogArgument = N3.frac (1501369051237682664061638399258910702685561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1585136122963303801902191218278624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1501369051237682664061638399258910702685561 : Int) * 1 * (1585136122963303801902191218278624400000000 : Int) = (1501369051237682664061638399258910702685561 : Int) * 99071007685206487618886951142414025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F01LogArgument / pow2z q11EdgeS002G030082F01LogK) = N3.frac (1501369051237682664061638399258910702685561) (1585136122963303801902191218278624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1585136122963303801902191218278624400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1041407552010 : Int) * 1585136122963303801902191218278624400000000 ≤ (1501369051237682664061638399258910702685561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016654031661273884210096268174105801742336 rfl
  have hInt18 : (1501369051237682664061638399258910702685561 : Int) * 1099511627776 < ((1041407552010 : Int)+1) * 1585136122963303801902191218278624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568482091302029917692094950104518598257663 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082F01LogArgument / pow2z q11EdgeS002G030082F01LogK)) = N3.frac (1041407552010) 1099511627776 := root129_rdn_cert (1041407552010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082F01LogDown = N3.frac (520703776005) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041407552010 : Int) * 549755813888 = (520703776005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082F01LogArgument / pow2z q11EdgeS002G030082F01LogK)) = q11EdgeS002G030082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082F01LogUp_exact : rup (q11EdgeS002G030082F01LogArgument / pow2z q11EdgeS002G030082F01LogK) = q11EdgeS002G030082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G030082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F01LogArgument = N3.frac (1501369051237682664061638399258910702685561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1585136122963303801902191218278624400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1501369051237682664061638399258910702685561 : Int) * 1 * (1585136122963303801902191218278624400000000 : Int) = (1501369051237682664061638399258910702685561 : Int) * 99071007685206487618886951142414025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F01LogArgument / pow2z q11EdgeS002G030082F01LogK) = N3.frac (1501369051237682664061638399258910702685561) (1585136122963303801902191218278624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1585136122963303801902191218278624400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1041407552011 : Int)-1) * 1585136122963303801902191218278624400000000 < (1501369051237682664061638399258910702685561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016654031661273884210096268174105801742335 rfl
  have hInt18 : (1501369051237682664061638399258910702685561 : Int) * 1099511627776 ≤ (1041407552011 : Int) * 1585136122963303801902191218278624400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 568482091302029917692094950104518598257664 rfl
  have hBridge19 : (rup (q11EdgeS002G030082F01LogArgument / pow2z q11EdgeS002G030082F01LogK)) = N3.frac (1041407552011) 1099511627776 := root129_rup_cert (1041407552011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082F01LogUp = N3.frac (1041407552011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041407552011 : Int) * 1099511627776 = (1041407552011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082F01LogArgument / pow2z q11EdgeS002G030082F01LogK)) = q11EdgeS002G030082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082F01LogY_exact : logCoordinate q11EdgeS002G030082F01LogDown = q11EdgeS002G030082F01LogY := by
  have hBridge1 : q11EdgeS002G030082F01LogDown = N3.frac (520703776005) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((520703776005 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-29052037883 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082F01LogDown - (1 : Rat)) = N3.frac (-29052037883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((520703776005 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1070459589893 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082F01LogDown + (1 : Rat)) = N3.frac (1070459589893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-29052037883 : Int) * 549755813888 * (1070459589893 : Int) = (-29052037883 : Int) * 549755813888 * (1070459589893 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082F01LogDown - (1 : Rat)) / (q11EdgeS002G030082F01LogDown + (1 : Rat))) = N3.frac (-29052037883) (1070459589893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082F01LogDown = ((q11EdgeS002G030082F01LogDown - (1 : Rat)) / (q11EdgeS002G030082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082F01LogDown = N3.frac (-29052037883) (1070459589893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt23 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-29052037883 : Int) * 1070459589893 = (-29052037883 : Int) * 1070459589893 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082F01LogDown = q11EdgeS002G030082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082F01LogH0 : Rat := ((622472241251419464803141590534883853048376476757268907862132439586448718530159022470113045845948081806929444793489730005412 : Rat) / 622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435)
def q11EdgeS002G030082F01LogH1 : Rat := ((181110449217384321884547197661453582756505830656886463921491229923982373860651198064254800251449193 : Rat) / 543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315)
def q11EdgeS002G030082F01LogH2 : Rat := ((94839831673299283289983869158674233893975169201863892344317188441082479392 : Rat) / 473949661146780680626857583452858978909825869535328776245226168557955132435)
def q11EdgeS002G030082F01LogH3 : Rat := ((11824219906962518104096779526636205966727602974429 : Rat) / 82722120447649566973346617817678364520743340774863)
def q11EdgeS002G030082F01LogH4 : Rat := ((1146574296152653148123740 : Rat) / 10312953602345007729763041)
def q11EdgeS002G030082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082F01LogP1 : Rat := ((844020905155267121689 : Rat) / 1145883733593889747751449)
def q11EdgeS002G030082F01LogP2 : Rat := ((712371288339116418153497696167586734212721 : Rat) / 1313049530915072491640422505042513722551481599601)
def q11EdgeS002G030082F01LogP3 : Rat := ((601256259590604825664572850030958522548049079330973651118805769 : Rat) / 1504602098878668827386849471278917393364526569953424686492781487485571849)
def q11EdgeS002G030082F01LogP4 : Rat := ((507472852449932543278907416109130753220429674259124762298475408265717191331678223841 : Rat) / 1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201)
def q11EdgeS002G030082F01LogP5 : Rat := ((428317696266517381502422722732767493940419681721330369257127249591105684856188277248428374846711927987449 : Rat) / 1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249)
def q11EdgeS002G030082F01LogP6 : Rat := ((361509089696884777401670581383444799929042352955639928901941170330463581275784906476234896474028036295586461265700048747681361 : Rat) / 2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801)
theorem q11EdgeS002G030082F01LogH6_exact : hsum (q11EdgeS002G030082F01LogY ^ 2) 6 0 = q11EdgeS002G030082F01LogH6 := by
  have hBridge1 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt2 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge6 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge8 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082F01LogH5_exact : hsum (q11EdgeS002G030082F01LogY ^ 2) 5 1 = q11EdgeS002G030082F01LogH5 := by
  have hBridge1 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt2 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge6 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge8 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (844020905155267121689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1145883733593889747751449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH6)) = q11EdgeS002G030082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 5 0 q11EdgeS002G030082F01LogH6 q11EdgeS002G030082F01LogH5 q11EdgeS002G030082F01LogH6_exact hBridge32
theorem q11EdgeS002G030082F01LogH4_exact : hsum (q11EdgeS002G030082F01LogY ^ 2) 4 2 = q11EdgeS002G030082F01LogH4 := by
  have hBridge1 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt2 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge6 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge8 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F01LogH4 = N3.frac (1146574296152653148123740) (10312953602345007729763041) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (844020905155267121689 : Int) * (1 : Int) * (1145883733593889747751449 : Int) = (76729173195933374699 : Int) * 1145883733593889747751449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH5) = N3.frac (76729173195933374699) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10312953602345007729763041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1145883733593889747751449 + (76729173195933374699 : Int) * 9) * (10312953602345007729763041 : Int) = (1146574296152653148123740 : Int) * 9 * 1145883733593889747751449 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH5)) = N3.frac (1146574296152653148123740) (10312953602345007729763041) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10312953602345007729763041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10312953602345007729763041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1146574296152653148123740 : Int) * 10312953602345007729763041 = (1146574296152653148123740 : Int) * 10312953602345007729763041 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH5)) = q11EdgeS002G030082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 4 1 q11EdgeS002G030082F01LogH5 q11EdgeS002G030082F01LogH4 q11EdgeS002G030082F01LogH5_exact hBridge32
theorem q11EdgeS002G030082F01LogH3_exact : hsum (q11EdgeS002G030082F01LogY ^ 2) 3 3 = q11EdgeS002G030082F01LogH3 := by
  have hBridge1 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt2 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge6 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge8 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F01LogH3 = N3.frac (11824219906962518104096779526636205966727602974429) (82722120447649566973346617817678364520743340774863) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F01LogH4 = N3.frac (1146574296152653148123740) (10312953602345007729763041) := rfl
  have hInt19 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10312953602345007729763041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11817445778235652424763802545382623502963334396409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (844020905155267121689 : Int) * (1146574296152653148123740 : Int) * (11817445778235652424763802545382623502963334396409 : Int) = (967732675266525618996711607654637680609796860 : Int) * 1145883733593889747751449 * 10312953602345007729763041 := rfl
  have hBridge23 : ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH4) = N3.frac (967732675266525618996711607654637680609796860) (11817445778235652424763802545382623502963334396409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11817445778235652424763802545382623502963334396409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82722120447649566973346617817678364520743340774863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11817445778235652424763802545382623502963334396409 + (967732675266525618996711607654637680609796860 : Int) * 7) * (82722120447649566973346617817678364520743340774863 : Int) = (11824219906962518104096779526636205966727602974429 : Int) * 7 * 11817445778235652424763802545382623502963334396409 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH4)) = N3.frac (11824219906962518104096779526636205966727602974429) (82722120447649566973346617817678364520743340774863) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82722120447649566973346617817678364520743340774863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82722120447649566973346617817678364520743340774863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11824219906962518104096779526636205966727602974429 : Int) * 82722120447649566973346617817678364520743340774863 = (11824219906962518104096779526636205966727602974429 : Int) * 82722120447649566973346617817678364520743340774863 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH4)) = q11EdgeS002G030082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 3 2 q11EdgeS002G030082F01LogH4 q11EdgeS002G030082F01LogH3 q11EdgeS002G030082F01LogH4_exact hBridge32
theorem q11EdgeS002G030082F01LogH2_exact : hsum (q11EdgeS002G030082F01LogY ^ 2) 2 4 = q11EdgeS002G030082F01LogH2 := by
  have hBridge1 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt2 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge6 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge8 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F01LogH2 = N3.frac (94839831673299283289983869158674233893975169201863892344317188441082479392) (473949661146780680626857583452858978909825869535328776245226168557955132435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F01LogH3 = N3.frac (11824219906962518104096779526636205966727602974429) (82722120447649566973346617817678364520743340774863) := rfl
  have hInt19 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82722120447649566973346617817678364520743340774863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94789932229356136125371516690571795781965173907065755249045233711591026487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (844020905155267121689 : Int) * (11824219906962518104096779526636205966727602974429 : Int) * (94789932229356136125371516690571795781965173907065755249045233711591026487 : Int) = (9979888788629432922470493620487622401999058959627419054390945898290581 : Int) * 1145883733593889747751449 * 82722120447649566973346617817678364520743340774863 := rfl
  have hBridge23 : ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH3) = N3.frac (9979888788629432922470493620487622401999058959627419054390945898290581) (94789932229356136125371516690571795781965173907065755249045233711591026487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94789932229356136125371516690571795781965173907065755249045233711591026487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473949661146780680626857583452858978909825869535328776245226168557955132435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94789932229356136125371516690571795781965173907065755249045233711591026487 + (9979888788629432922470493620487622401999058959627419054390945898290581 : Int) * 5) * (473949661146780680626857583452858978909825869535328776245226168557955132435 : Int) = (94839831673299283289983869158674233893975169201863892344317188441082479392 : Int) * 5 * 94789932229356136125371516690571795781965173907065755249045233711591026487 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH3)) = N3.frac (94839831673299283289983869158674233893975169201863892344317188441082479392) (473949661146780680626857583452858978909825869535328776245226168557955132435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473949661146780680626857583452858978909825869535328776245226168557955132435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473949661146780680626857583452858978909825869535328776245226168557955132435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94839831673299283289983869158674233893975169201863892344317188441082479392 : Int) * 473949661146780680626857583452858978909825869535328776245226168557955132435 = (94839831673299283289983869158674233893975169201863892344317188441082479392 : Int) * 473949661146780680626857583452858978909825869535328776245226168557955132435 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH3)) = q11EdgeS002G030082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 2 3 q11EdgeS002G030082F01LogH3 q11EdgeS002G030082F01LogH2 q11EdgeS002G030082F01LogH3_exact hBridge32
theorem q11EdgeS002G030082F01LogH1_exact : hsum (q11EdgeS002G030082F01LogY ^ 2) 1 5 = q11EdgeS002G030082F01LogH1 := by
  have hBridge1 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt2 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge6 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge8 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F01LogH1 = N3.frac (181110449217384321884547197661453582756505830656886463921491229923982373860651198064254800251449193) (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F01LogH2 = N3.frac (94839831673299283289983869158674233893975169201863892344317188441082479392) (473949661146780680626857583452858978909825869535328776245226168557955132435) := rfl
  have hInt19 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473949661146780680626857583452858978909825869535328776245226168557955132435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (844020905155267121689 : Int) * (94839831673299283289983869158674233893975169201863892344317188441082479392 : Int) * (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 : Int) = (80046800573671233103645998993408225178881522681209981023683330973338265821375587294643498733088 : Int) * 1145883733593889747751449 * 473949661146780680626857583452858978909825869535328776245226168557955132435 := rfl
  have hBridge23 : ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH2) = N3.frac (80046800573671233103645998993408225178881522681209981023683330973338265821375587294643498733088) (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 + (80046800573671233103645998993408225178881522681209981023683330973338265821375587294643498733088 : Int) * 3) * (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 : Int) = (181110449217384321884547197661453582756505830656886463921491229923982373860651198064254800251449193 : Int) * 3 * 543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH2)) = N3.frac (181110449217384321884547197661453582756505830656886463921491229923982373860651198064254800251449193) (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181110449217384321884547197661453582756505830656886463921491229923982373860651198064254800251449193 : Int) * 543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 = (181110449217384321884547197661453582756505830656886463921491229923982373860651198064254800251449193 : Int) * 543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH2)) = q11EdgeS002G030082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 1 4 q11EdgeS002G030082F01LogH2 q11EdgeS002G030082F01LogH1 q11EdgeS002G030082F01LogH2_exact hBridge32
theorem q11EdgeS002G030082F01LogH0_exact : hsum (q11EdgeS002G030082F01LogY ^ 2) 0 6 = q11EdgeS002G030082F01LogH0 := by
  have hBridge1 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt2 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge6 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge8 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F01LogH0 = N3.frac (622472241251419464803141590534883853048376476757268907862132439586448718530159022470113045845948081806929444793489730005412) (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F01LogH1 = N3.frac (181110449217384321884547197661453582756505830656886463921491229923982373860651198064254800251449193) (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315) := rfl
  have hInt19 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (844020905155267121689 : Int) * (181110449217384321884547197661453582756505830656886463921491229923982373860651198064254800251449193 : Int) * (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 : Int) = (152861005281533755247591897605762672081603295487281480626307694229557771328868417541239406957448666749123814648131846977 : Int) * 1145883733593889747751449 * 543091207250431951954330654987380523593980847402615761821402639779027106784489467430880470258148315 := rfl
  have hBridge23 : ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH1) = N3.frac (152861005281533755247591897605762672081603295487281480626307694229557771328868417541239406957448666749123814648131846977) (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 + (152861005281533755247591897605762672081603295487281480626307694229557771328868417541239406957448666749123814648131846977 : Int) * 1) * (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 : Int) = (622472241251419464803141590534883853048376476757268907862132439586448718530159022470113045845948081806929444793489730005412 : Int) * 1 * 622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH1)) = N3.frac (622472241251419464803141590534883853048376476757268907862132439586448718530159022470113045845948081806929444793489730005412) (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (622472241251419464803141590534883853048376476757268907862132439586448718530159022470113045845948081806929444793489730005412 : Int) * 622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 = (622472241251419464803141590534883853048376476757268907862132439586448718530159022470113045845948081806929444793489730005412 : Int) * 622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082F01LogY ^ 2) * q11EdgeS002G030082F01LogH1)) = q11EdgeS002G030082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 0 5 q11EdgeS002G030082F01LogH1 q11EdgeS002G030082F01LogH0 q11EdgeS002G030082F01LogH1_exact hBridge32
theorem q11EdgeS002G030082F01LogP0_exact : (q11EdgeS002G030082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082F01LogP0 := by
  have hBridge1 : q11EdgeS002G030082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082F01LogP1_exact : (q11EdgeS002G030082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082F01LogP1 := by
  have hBridge1 : q11EdgeS002G030082F01LogP1 = N3.frac (844020905155267121689) (1145883733593889747751449) := rfl
  have hBridge2 : q11EdgeS002G030082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt4 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge8 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge10 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (844020905155267121689 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1 * 1145883733593889747751449 := rfl
  have hBridge15 : (q11EdgeS002G030082F01LogP0 * (q11EdgeS002G030082F01LogY ^ 2)) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (844020905155267121689 : Int) * 1145883733593889747751449 = (844020905155267121689 : Int) * 1145883733593889747751449 := rfl
  have hBridge19 : (q11EdgeS002G030082F01LogP0 * (q11EdgeS002G030082F01LogY ^ 2)) = q11EdgeS002G030082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 0 q11EdgeS002G030082F01LogP0 q11EdgeS002G030082F01LogP1 q11EdgeS002G030082F01LogP0_exact hBridge19
theorem q11EdgeS002G030082F01LogP2_exact : (q11EdgeS002G030082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082F01LogP2 := by
  have hBridge1 : q11EdgeS002G030082F01LogP2 = N3.frac (712371288339116418153497696167586734212721) (1313049530915072491640422505042513722551481599601) := rfl
  have hBridge2 : q11EdgeS002G030082F01LogP1 = N3.frac (844020905155267121689) (1145883733593889747751449) := rfl
  have hBridge3 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt4 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge8 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge10 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge9.trans hBridge8
  have hInt11 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1313049530915072491640422505042513722551481599601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (844020905155267121689 : Int) * (844020905155267121689 : Int) * (1313049530915072491640422505042513722551481599601 : Int) = (712371288339116418153497696167586734212721 : Int) * 1145883733593889747751449 * 1145883733593889747751449 := rfl
  have hBridge15 : (q11EdgeS002G030082F01LogP1 * (q11EdgeS002G030082F01LogY ^ 2)) = N3.frac (712371288339116418153497696167586734212721) (1313049530915072491640422505042513722551481599601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1313049530915072491640422505042513722551481599601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1313049530915072491640422505042513722551481599601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (712371288339116418153497696167586734212721 : Int) * 1313049530915072491640422505042513722551481599601 = (712371288339116418153497696167586734212721 : Int) * 1313049530915072491640422505042513722551481599601 := rfl
  have hBridge19 : (q11EdgeS002G030082F01LogP1 * (q11EdgeS002G030082F01LogY ^ 2)) = q11EdgeS002G030082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 1 q11EdgeS002G030082F01LogP1 q11EdgeS002G030082F01LogP2 q11EdgeS002G030082F01LogP1_exact hBridge19
theorem q11EdgeS002G030082F01LogP3_exact : (q11EdgeS002G030082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082F01LogP3 := by
  have hBridge1 : q11EdgeS002G030082F01LogP3 = N3.frac (601256259590604825664572850030958522548049079330973651118805769) (1504602098878668827386849471278917393364526569953424686492781487485571849) := rfl
  have hBridge2 : q11EdgeS002G030082F01LogP2 = N3.frac (712371288339116418153497696167586734212721) (1313049530915072491640422505042513722551481599601) := rfl
  have hBridge3 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt4 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge8 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge10 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge9.trans hBridge8
  have hInt11 : (1313049530915072491640422505042513722551481599601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1504602098878668827386849471278917393364526569953424686492781487485571849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (712371288339116418153497696167586734212721 : Int) * (844020905155267121689 : Int) * (1504602098878668827386849471278917393364526569953424686492781487485571849 : Int) = (601256259590604825664572850030958522548049079330973651118805769 : Int) * 1313049530915072491640422505042513722551481599601 * 1145883733593889747751449 := rfl
  have hBridge15 : (q11EdgeS002G030082F01LogP2 * (q11EdgeS002G030082F01LogY ^ 2)) = N3.frac (601256259590604825664572850030958522548049079330973651118805769) (1504602098878668827386849471278917393364526569953424686492781487485571849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1504602098878668827386849471278917393364526569953424686492781487485571849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1504602098878668827386849471278917393364526569953424686492781487485571849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (601256259590604825664572850030958522548049079330973651118805769 : Int) * 1504602098878668827386849471278917393364526569953424686492781487485571849 = (601256259590604825664572850030958522548049079330973651118805769 : Int) * 1504602098878668827386849471278917393364526569953424686492781487485571849 := rfl
  have hBridge19 : (q11EdgeS002G030082F01LogP2 * (q11EdgeS002G030082F01LogY ^ 2)) = q11EdgeS002G030082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 2 q11EdgeS002G030082F01LogP2 q11EdgeS002G030082F01LogP3 q11EdgeS002G030082F01LogP2_exact hBridge19
theorem q11EdgeS002G030082F01LogP4_exact : (q11EdgeS002G030082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082F01LogP4 := by
  have hBridge1 : q11EdgeS002G030082F01LogP4 = N3.frac (507472852449932543278907416109130753220429674259124762298475408265717191331678223841) (1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201) := rfl
  have hBridge2 : q11EdgeS002G030082F01LogP3 = N3.frac (601256259590604825664572850030958522548049079330973651118805769) (1504602098878668827386849471278917393364526569953424686492781487485571849) := rfl
  have hBridge3 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt4 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge8 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge10 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge9.trans hBridge8
  have hInt11 : (1504602098878668827386849471278917393364526569953424686492781487485571849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601256259590604825664572850030958522548049079330973651118805769 : Int) * (844020905155267121689 : Int) * (1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201 : Int) = (507472852449932543278907416109130753220429674259124762298475408265717191331678223841 : Int) * 1504602098878668827386849471278917393364526569953424686492781487485571849 * 1145883733593889747751449 := rfl
  have hBridge15 : (q11EdgeS002G030082F01LogP3 * (q11EdgeS002G030082F01LogY ^ 2)) = N3.frac (507472852449932543278907416109130753220429674259124762298475408265717191331678223841) (1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (507472852449932543278907416109130753220429674259124762298475408265717191331678223841 : Int) * 1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201 = (507472852449932543278907416109130753220429674259124762298475408265717191331678223841 : Int) * 1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201 := rfl
  have hBridge19 : (q11EdgeS002G030082F01LogP3 * (q11EdgeS002G030082F01LogY ^ 2)) = q11EdgeS002G030082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 3 q11EdgeS002G030082F01LogP3 q11EdgeS002G030082F01LogP4 q11EdgeS002G030082F01LogP3_exact hBridge19
theorem q11EdgeS002G030082F01LogP5_exact : (q11EdgeS002G030082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082F01LogP5 := by
  have hBridge1 : q11EdgeS002G030082F01LogP5 = N3.frac (428317696266517381502422722732767493940419681721330369257127249591105684856188277248428374846711927987449) (1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249) := rfl
  have hBridge2 : q11EdgeS002G030082F01LogP4 = N3.frac (507472852449932543278907416109130753220429674259124762298475408265717191331678223841) (1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201) := rfl
  have hBridge3 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt4 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge8 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge10 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge9.trans hBridge8
  have hInt11 : (1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507472852449932543278907416109130753220429674259124762298475408265717191331678223841 : Int) * (844020905155267121689 : Int) * (1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249 : Int) = (428317696266517381502422722732767493940419681721330369257127249591105684856188277248428374846711927987449 : Int) * 1724099070636291910966129063452001662203113801278145275623500443742943196141236404542477683359201 * 1145883733593889747751449 := rfl
  have hBridge15 : (q11EdgeS002G030082F01LogP4 * (q11EdgeS002G030082F01LogY ^ 2)) = N3.frac (428317696266517381502422722732767493940419681721330369257127249591105684856188277248428374846711927987449) (1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (428317696266517381502422722732767493940419681721330369257127249591105684856188277248428374846711927987449 : Int) * 1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249 = (428317696266517381502422722732767493940419681721330369257127249591105684856188277248428374846711927987449 : Int) * 1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249 := rfl
  have hBridge19 : (q11EdgeS002G030082F01LogP4 * (q11EdgeS002G030082F01LogY ^ 2)) = q11EdgeS002G030082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 4 q11EdgeS002G030082F01LogP4 q11EdgeS002G030082F01LogP5 q11EdgeS002G030082F01LogP4_exact hBridge19
theorem q11EdgeS002G030082F01LogP6_exact : (q11EdgeS002G030082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082F01LogP6 := by
  have hBridge1 : q11EdgeS002G030082F01LogP6 = N3.frac (361509089696884777401670581383444799929042352955639928901941170330463581275784906476234896474028036295586461265700048747681361) (2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801) := rfl
  have hBridge2 : q11EdgeS002G030082F01LogP5 = N3.frac (428317696266517381502422722732767493940419681721330369257127249591105684856188277248428374846711927987449) (1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249) := rfl
  have hBridge3 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hInt4 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge8 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge10 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge9.trans hBridge8
  have hInt11 : (1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (428317696266517381502422722732767493940419681721330369257127249591105684856188277248428374846711927987449 : Int) * (844020905155267121689 : Int) * (2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801 : Int) = (361509089696884777401670581383444799929042352955639928901941170330463581275784906476234896474028036295586461265700048747681361 : Int) * 1975617080146469622374266662340565366273951979243751194861924228229267177012159219214513671234890898857715304694735232249 * 1145883733593889747751449 := rfl
  have hBridge15 : (q11EdgeS002G030082F01LogP5 * (q11EdgeS002G030082F01LogY ^ 2)) = N3.frac (361509089696884777401670581383444799929042352955639928901941170330463581275784906476234896474028036295586461265700048747681361) (2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (361509089696884777401670581383444799929042352955639928901941170330463581275784906476234896474028036295586461265700048747681361 : Int) * 2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801 = (361509089696884777401670581383444799929042352955639928901941170330463581275784906476234896474028036295586461265700048747681361 : Int) * 2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801 := rfl
  have hBridge19 : (q11EdgeS002G030082F01LogP5 * (q11EdgeS002G030082F01LogY ^ 2)) = q11EdgeS002G030082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01LogY ^ 2) 5 q11EdgeS002G030082F01LogP5 q11EdgeS002G030082F01LogP6 q11EdgeS002G030082F01LogP5_exact hBridge19
def q11EdgeS002G030082F01LogPositive : QI := ⟨((2988797872025 : Rat) / 1099511627776), ((2988797872027 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082F01LogPositive_exact : logPos q11EdgeS002G030082F01LogArgument q11EdgeS002G030082F01LogK = q11EdgeS002G030082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082F01LogArgument q11EdgeS002G030082F01LogK q11EdgeS002G030082F01LogDown q11EdgeS002G030082F01LogUp q11EdgeS002G030082F01LogY q11EdgeS002G030082F01LogH0 q11EdgeS002G030082F01LogP6 q11EdgeS002G030082F01LogPositive
    q11EdgeS002G030082F01LogDown_exact q11EdgeS002G030082F01LogUp_exact q11EdgeS002G030082F01LogY_exact q11EdgeS002G030082F01LogH0_exact q11EdgeS002G030082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F01LogDown = N3.frac (520703776005) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G030082F01LogUp = N3.frac (1041407552011) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082F01LogY = N3.frac (-29052037883) (1070459589893) := rfl
  have hBridge7 : q11EdgeS002G030082F01LogH0 = N3.frac (622472241251419464803141590534883853048376476757268907862132439586448718530159022470113045845948081806929444793489730005412) (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435) := rfl
  have hBridge8 : q11EdgeS002G030082F01LogP6 = N3.frac (361509089696884777401670581383444799929042352955639928901941170330463581275784906476234896474028036295586461265700048747681361) (2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (520703776005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520703776004 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1070459589893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070459589892 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-29052037883 : Int) * 1 < (0 : Int) * 1070459589893 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29052037882 rfl
  have hBridge16 : q11EdgeS002G030082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G030082F01LogY) = N3.frac (29052037883) (1070459589893) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29052037883) (1070459589893))
  have hInt18 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-29052037883 : Int) * (622472241251419464803141590534883853048376476757268907862132439586448718530159022470113045845948081806929444793489730005412 : Int) * (666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455 : Int) = (-18084087133952153618984454625632319931766438434398245306828708176028717024174983998815972443208999454706097322048620747888671219022796 : Int) * 1070459589893 * 622319380246137931047893998637278090376294873461781626381506131892219160758830154052571806438990633140180320978841598158435 := rfl
  have hBridge22 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogH0) = N3.frac (-18084087133952153618984454625632319931766438434398245306828708176028717024174983998815972443208999454706097322048620747888671219022796) (666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18084087133952153618984454625632319931766438434398245306828708176028717024174983998815972443208999454706097322048620747888671219022796 : Int) * (666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455 : Int) = (-36168174267904307237968909251264639863532876868796490613657416352057434048349967997631944886417998909412194644097241495777342438045592 : Int) * 1 * 666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogH0)) = N3.frac (-36168174267904307237968909251264639863532876868796490613657416352057434048349967997631944886417998909412194644097241495777342438045592) (666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2423335831494044578408305293098140144055952296963052531696531255587705743163765540143250121259256438797249773326410725912885736073365472573531036114234758293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29052037883 : Int) * (361509089696884777401670581383444799929042352955639928901941170330463581275784906476234896474028036295586461265700048747681361 : Int) * (2423335831494044578408305293098140144055952296963052531696531255587705743163765540143250121259256438797249773326410725912885736073365472573531036114234758293 : Int) = (10502575768922741540159356037838472876577894149978708232966621472677983592175952573507188251570045636063476858393029944732585608184998763 : Int) * 1070459589893 * 2263827475950095527038966052414280777908001497001123313656007743504730124113112633633702298895806599088061866425834295735021632826898946541278801 := rfl
  have hBridge32 : ((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) = N3.frac (10502575768922741540159356037838472876577894149978708232966621472677983592175952573507188251570045636063476858393029944732585608184998763) (2423335831494044578408305293098140144055952296963052531696531255587705743163765540143250121259256438797249773326410725912885736073365472573531036114234758293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1070459589893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-29052037883 : Int) * (-29052037883 : Int) * (1145883733593889747751449 : Int) = (844020905155267121689 : Int) * 1070459589893 * 1070459589893 := rfl
  have hBridge37 : (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) = N3.frac (844020905155267121689) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G030082F01LogY ^ 2) = (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogY) := pow_two q11EdgeS002G030082F01LogY
  have hBridge39 : (q11EdgeS002G030082F01LogY ^ 2) = N3.frac (844020905155267121689) (1145883733593889747751449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1145883733593889747751449 - (844020905155267121689 : Int) * 1) * (1145883733593889747751449 : Int) = (1145039712688734480629760 : Int) * 1 * 1145883733593889747751449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2)) = N3.frac (1145039712688734480629760) (1145883733593889747751449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2423335831494044578408305293098140144055952296963052531696531255587705743163765540143250121259256438797249773326410725912885736073365472573531036114234758293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1145883733593889747751449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2421550880680947791564851929769254069706158510285450779993794305444016670205573706217542797907281732200223699683938218383991189590378578459717644971220664320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1145039712688734480629760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10502575768922741540159356037838472876577894149978708232966621472677983592175952573507188251570045636063476858393029944732585608184998763 : Int) * 1145883733593889747751449 * (2421550880680947791564851929769254069706158510285450779993794305444016670205573706217542797907281732200223699683938218383991189590378578459717644971220664320 : Int) = (10502575768922741540159356037838472876577894149978708232966621472677983592175952573507188251570045636063476858393029944732585608184998763 : Int) * 2423335831494044578408305293098140144055952296963052531696531255587705743163765540143250121259256438797249773326410725912885736073365472573531036114234758293 * (1145039712688734480629760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) / ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2))) = N3.frac (10502575768922741540159356037838472876577894149978708232966621472677983592175952573507188251570045636063476858393029944732585608184998763) (2421550880680947791564851929769254069706158510285450779993794305444016670205573706217542797907281732200223699683938218383991189590378578459717644971220664320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2421550880680947791564851929769254069706158510285450779993794305444016670205573706217542797907281732200223699683938218383991189590378578459717644971220664320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1210775440340473895782425964884627034853079255142725389996897152722008335102786853108771398953640866100111849841969109191995594795189289229858822485610332160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10502575768922741540159356037838472876577894149978708232966621472677983592175952573507188251570045636063476858393029944732585608184998763 : Int) * (1210775440340473895782425964884627034853079255142725389996897152722008335102786853108771398953640866100111849841969109191995594795189289229858822485610332160 : Int) = (10502575768922741540159356037838472876577894149978708232966621472677983592175952573507188251570045636063476858393029944732585608184998763 : Int) * 1 * 2421550880680947791564851929769254069706158510285450779993794305444016670205573706217542797907281732200223699683938218383991189590378578459717644971220664320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) / ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2)))) = N3.frac (10502575768922741540159356037838472876577894149978708232966621472677983592175952573507188251570045636063476858393029944732585608184998763) (1210775440340473895782425964884627034853079255142725389996897152722008335102786853108771398953640866100111849841969109191995594795189289229858822485610332160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G030082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G030082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G030082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G030082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1041407552011 : Int) * 549755813888 - (520703776005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G030082F01LogUp - q11EdgeS002G030082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1041407552010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (520703776005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1041407552010 : Int) = (1 : Int) * 1099511627776 * (520703776005 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G030082F01LogUp - q11EdgeS002G030082F01LogDown) / q11EdgeS002G030082F01LogDown) = N3.frac (1) (1041407552010) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1210775440340473895782425964884627034853079255142725389996897152722008335102786853108771398953640866100111849841969109191995594795189289229858822485610332160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-36168174267904307237968909251264639863532876868796490613657416352057434048349967997631944886417998909412194644097241495777342438045592 : Int) * 1210775440340473895782425964884627034853079255142725389996897152722008335102786853108771398953640866100111849841969109191995594795189289229858822485610332160 - (10502575768922741540159356037838472876577894149978708232966621472677983592175952573507188251570045636063476858393029944732585608184998763 : Int) * 666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455) * (3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480 : Int) = (-197209504153320131093675148622389026337828763357573522974810039649647716929453720239529182147473061633731596172568336333770715296514382456957310139772863041 : Int) * 666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455 * 1210775440340473895782425964884627034853079255142725389996897152722008335102786853108771398953640866100111849841969109191995594795189289229858822485610332160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) / ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2))))) = N3.frac (-197209504153320131093675148622389026337828763357573522974810039649647716929453720239529182147473061633731596172568336333770715296514382456957310139772863041) (3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G030082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (346405632116453331694343366113079176383899475615327469824856897179224491625629478390342158971874484853776507332411511190031698645169054764707228418048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-197209504153320131093675148622389026337828763357573522974810039649647716929453720239529182147473061633731596172568336333770715296514382456957310139772863041 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480) * (346405632116453331694343366113079176383899475615327469824856897179224491625629478390342158971874484853776507332411511190031698645169054764707228418048000000000000000000000 : Int) = (941632985020197759677902910006326012325559766551590173338660305618621823714891626363649029045187863858477262338966333214339333605651588873017646858144292130374523091991439 : Int) * 3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) / ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2))))) + ((q11EdgeS002G030082F01LogK : Rat) * L2.lo)) = N3.frac (941632985020197759677902910006326012325559766551590173338660305618621823714891626363649029045187863858477262338966333214339333605651588873017646858144292130374523091991439) (346405632116453331694343366113079176383899475615327469824856897179224491625629478390342158971874484853776507332411511190031698645169054764707228418048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1210775440340473895782425964884627034853079255142725389996897152722008335102786853108771398953640866100111849841969109191995594795189289229858822485610332160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-36168174267904307237968909251264639863532876868796490613657416352057434048349967997631944886417998909412194644097241495777342438045592 : Int) * 1210775440340473895782425964884627034853079255142725389996897152722008335102786853108771398953640866100111849841969109191995594795189289229858822485610332160 + (10502575768922741540159356037838472876577894149978708232966621472677983592175952573507188251570045636063476858393029944732585608184998763 : Int) * 666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455) * (3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480 : Int) = (-197209504153320131030659694008852577096872627130542685715342674749775467531653991403461280594417346192688466663148062517389854146156202788561796490662870463 : Int) * 666167748560746735066640121522596605486002800294737088985469603505009690903573965385558027882616089876105841175079881494887034138697455 * 1210775440340473895782425964884627034853079255142725389996897152722008335102786853108771398953640866100111849841969109191995594795189289229858822485610332160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) / ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2))))) = N3.frac (-197209504153320131030659694008852577096872627130542685715342674749775467531653991403461280594417346192688466663148062517389854146156202788561796490662870463) (3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1041407552010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (103780752029183476781350796990110888701692507583662176285448327376172143008810301695037548481740645665723872843597352216456765268159081933987899070195171328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-197209504153320131030659694008852577096872627130542685715342674749775467531653991403461280594417346192688466663148062517389854146156202788561796490662870463 : Int) * 1041407552010 + (1 : Int) * 3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480) * (103780752029183476781350796990110888701692507583662176285448327376172143008810301695037548481740645665723872843597352216456765268159081933987899070195171328 : Int) = (-5634557261423778004196821226934400311631666809816304349617170213357343501698744989729364039985109212759899100357568391980053818446738797615088590767314869 : Int) * 3632326321021421687347277894653881104559237765428176169990691458166025005308360559326314196860922598300335549525907327575986784385567867689576467456830996480 * 1041407552010 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) / ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2))))) + ((q11EdgeS002G030082F01LogUp - q11EdgeS002G030082F01LogDown) / q11EdgeS002G030082F01LogDown)) = N3.frac (-5634557261423778004196821226934400311631666809816304349617170213357343501698744989729364039985109212759899100357568391980053818446738797615088590767314869) (103780752029183476781350796990110888701692507583662176285448327376172143008810301695037548481740645665723872843597352216456765268159081933987899070195171328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G030082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (103780752029183476781350796990110888701692507583662176285448327376172143008810301695037548481740645665723872843597352216456765268159081933987899070195171328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (49486518873779047384906195159011310911985639373618209974979556739889213089375639770048879853124926407682358190344501598575956949309864966386746916864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5634557261423778004196821226934400311631666809816304349617170213357343501698744989729364039985109212759899100357568391980053818446738797615088590767314869 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 103780752029183476781350796990110888701692507583662176285448327376172143008810301695037548481740645665723872843597352216456765268159081933987899070195171328) * (49486518873779047384906195159011310911985639373618209974979556739889213089375639770048879853124926407682358190344501598575956949309864966386746916864000000000000000000000 : Int) = (134518997860075770262057208042031747943101216919880193589674223756618136995678253602852984613283658392185577975558372922260570316284443424659002540039528529926766874134983 : Int) * 103780752029183476781350796990110888701692507583662176285448327376172143008810301695037548481740645665723872843597352216456765268159081933987899070195171328 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) / ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2))))) + ((q11EdgeS002G030082F01LogUp - q11EdgeS002G030082F01LogDown) / q11EdgeS002G030082F01LogDown)) + ((q11EdgeS002G030082F01LogK : Rat) * L2.hi)) = N3.frac (134518997860075770262057208042031747943101216919880193589674223756618136995678253602852984613283658392185577975558372922260570316284443424659002540039528529926766874134983) (49486518873779047384906195159011310911985639373618209974979556739889213089375639770048879853124926407682358190344501598575956949309864966386746916864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (346405632116453331694343366113079176383899475615327469824856897179224491625629478390342158971874484853776507332411511190031698645169054764707228418048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2988797872025 : Int) * 346405632116453331694343366113079176383899475615327469824856897179224491625629478390342158971874484853776507332411511190031698645169054764707228418048000000000000000000000 ≤ (941632985020197759677902910006326012325559766551590173338660305618621823714891626363649029045187863858477262338966333214339333605651588873017646858144292130374523091991439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748222604545670696214372868870980909350482776695402438134440074393470362372593853689094394296410952720149379038694195731327754710894173893298644158697395207684346609664 rfl
  have hInt115 : (941632985020197759677902910006326012325559766551590173338660305618621823714891626363649029045187863858477262338966333214339333605651588873017646858144292130374523091991439 : Int) * 1099511627776 < ((2988797872025 : Int)+1) * 346405632116453331694343366113079176383899475615327469824856897179224491625629478390342158971874484853776507332411511190031698645169054764707228418048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345657409511907660998128993244208195474548992838632067386722457104831021263256884536653064577578073901056357953372816994300370890458160590813929773889302604792315653390335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) / ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2))))) + ((q11EdgeS002G030082F01LogK : Rat) * L2.lo))) = N3.frac (2988797872025) 1099511627776 := root129_rdn_cert (2988797872025 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (49486518873779047384906195159011310911985639373618209974979556739889213089375639770048879853124926407682358190344501598575956949309864966386746916864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2988797872027 : Int)-1) * 49486518873779047384906195159011310911985639373618209974979556739889213089375639770048879853124926407682358190344501598575956949309864966386746916864000000000000000000000 < (134518997860075770262057208042031747943101216919880193589674223756618136995678253602852984613283658392185577975558372922260570316284443424659002540039528529926766874134983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2867930618478661850936255382406506962799091302560501154851388445185402353393674746673637593403140334402716587386172056104389246882697279641096076907775853030470276087807 rfl
  have hInt119 : (134518997860075770262057208042031747943101216919880193589674223756618136995678253602852984613283658392185577975558372922260570316284443424659002540039528529926766874134983 : Int) * 1099511627776 ≤ (2988797872027 : Int) * 49486518873779047384906195159011310911985639373618209974979556739889213089375639770048879853124926407682358190344501598575956949309864966386746916864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46618588255300385533969939776604803949186548071057708820128168294703810735981965023375242259721786073279641602958329542471567702427167686745650839956224146969529723912192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) / ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2))))) + ((q11EdgeS002G030082F01LogUp - q11EdgeS002G030082F01LogDown) / q11EdgeS002G030082F01LogDown)) + ((q11EdgeS002G030082F01LogK : Rat) * L2.hi))) = N3.frac (2988797872027) 1099511627776 := root129_rup_cert (2988797872027 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G030082F01LogPositive.lo = N3.frac (2988797872025) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G030082F01LogPositive.hi = N3.frac (2988797872027) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2988797872025 : Int) * 1099511627776 = (2988797872025 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) / ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2))))) + ((q11EdgeS002G030082F01LogK : Rat) * L2.lo))) = q11EdgeS002G030082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2988797872027 : Int) * 1099511627776 = (2988797872027 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G030082F01LogY * q11EdgeS002G030082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F01LogY) * q11EdgeS002G030082F01LogP6) / ((1 : Rat) - (q11EdgeS002G030082F01LogY ^ 2))))) + ((q11EdgeS002G030082F01LogUp - q11EdgeS002G030082F01LogDown) / q11EdgeS002G030082F01LogDown)) + ((q11EdgeS002G030082F01LogK : Rat) * L2.hi))) = q11EdgeS002G030082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G030082F01LogValue : QI := ⟨((2988797872025 : Rat) / 1099511627776), ((2988797872027 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082F01LogValue_exact : logI q11EdgeS002G030082F01LogArgument = q11EdgeS002G030082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082F01LogArgument q11EdgeS002G030082F01LogK q11EdgeS002G030082F01LogPositive q11EdgeS002G030082F01LogValue q11EdgeS002G030082F01LogK_exact q11EdgeS002G030082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F01LogArgument = N3.frac (1501369051237682664061638399258910702685561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (1501369051237682664061638399258910702685561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501369051237682664061638399258910702685560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082F01LogPositive.lo = N3.frac (2988797872025) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G030082F01LogPositive.hi = N3.frac (2988797872027) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G030082F01LogValue.lo = N3.frac (2988797872025) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G030082F01LogValue.hi = N3.frac (2988797872027) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2988797872025 : Int) * 1099511627776 = (2988797872025 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G030082F01LogPositive.lo = q11EdgeS002G030082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2988797872027 : Int) * 1099511627776 = (2988797872027 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G030082F01LogPositive.hi = q11EdgeS002G030082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082F01AtanMagnitude : Rat := ((1223794437244737854581 : Rat) / 60796600287500000000)
def q11EdgeS002G030082F01AtanReduced : Rat := ((60796600287500000000 : Rat) / 1223794437244737854581)
def q11EdgeS002G030082F01AtanRatio : Rat := ((60796600287500000000 : Rat) / 1223794437244737854581)
def q11EdgeS002G030082F01AtanDown : Rat := ((1706949481 : Rat) / 34359738368)
def q11EdgeS002G030082F01AtanUp : Rat := ((54622383393 : Rat) / 1099511627776)
def q11EdgeS002G030082F01AtanIndex : Nat := 0
theorem q11EdgeS002G030082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082F01AtanArgument = q11EdgeS002G030082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082F01AtanArgument = N3.frac (1223794437244737854581) (60796600287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (0 : Int) * 60796600287500000000 ≤ (1223794437244737854581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223794437244737854581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082F01AtanMagnitude = N3.frac (1223794437244737854581) (60796600287500000000) := rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1223794437244737854581 : Int) * 60796600287500000000 = (1223794437244737854581 : Int) * 60796600287500000000 := rfl
  have hBridge11 : q11EdgeS002G030082F01AtanArgument = q11EdgeS002G030082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082F01AtanMagnitude = q11EdgeS002G030082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G030082F01AtanMagnitude = N3.frac (1223794437244737854581) (60796600287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (1 : Int) * 60796600287500000000 < (1223794437244737854581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162997836957237854580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1223794437244737854581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1223794437244737854581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60796600287500000000 * (1223794437244737854581 : Int) = (60796600287500000000 : Int) * 1 * (1223794437244737854581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082F01AtanMagnitude) = N3.frac (60796600287500000000) (1223794437244737854581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082F01AtanReduced = N3.frac (60796600287500000000) (1223794437244737854581) := rfl
  have hInt14 : (1223794437244737854581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1223794437244737854581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60796600287500000000 : Int) * 1223794437244737854581 = (60796600287500000000 : Int) * 1223794437244737854581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082F01AtanMagnitude) = q11EdgeS002G030082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082F01AtanIndex_exact : atIdx q11EdgeS002G030082F01AtanReduced = q11EdgeS002G030082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G030082F01AtanReduced = N3.frac (60796600287500000000) (1223794437244737854581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1223794437244737854581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223794437244737854580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60796600287500000000 : Int) * 8 < (1 : Int) * 1223794437244737854581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737421634944737854580 rfl
  have hBridge13 : q11EdgeS002G030082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G030082F01AtanIndex]
theorem q11EdgeS002G030082F01AtanRatio_exact : (q11EdgeS002G030082F01AtanReduced - (q11EdgeS002G030082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082F01AtanReduced * ((q11EdgeS002G030082F01AtanIndex : Rat) / 4)) = q11EdgeS002G030082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G030082F01AtanReduced = N3.frac (60796600287500000000) (1223794437244737854581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G030082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G030082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1223794437244737854581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1223794437244737854581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60796600287500000000 : Int) * 1 - (0 : Int) * 1223794437244737854581) * (1223794437244737854581 : Int) = (60796600287500000000 : Int) * 1223794437244737854581 * 1 := rfl
  have hBridge16 : (q11EdgeS002G030082F01AtanReduced - ((q11EdgeS002G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (60796600287500000000) (1223794437244737854581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1223794437244737854581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60796600287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1223794437244737854581 * 1 := rfl
  have hBridge22 : (q11EdgeS002G030082F01AtanReduced * ((q11EdgeS002G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082F01AtanReduced * ((q11EdgeS002G030082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1223794437244737854581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1223794437244737854581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60796600287500000000 : Int) * 1 * (1223794437244737854581 : Int) = (60796600287500000000 : Int) * 1223794437244737854581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082F01AtanReduced - ((q11EdgeS002G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082F01AtanReduced * ((q11EdgeS002G030082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60796600287500000000) (1223794437244737854581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082F01AtanRatio = N3.frac (60796600287500000000) (1223794437244737854581) := rfl
  have hInt35 : (1223794437244737854581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1223794437244737854581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60796600287500000000 : Int) * 1223794437244737854581 = (60796600287500000000 : Int) * 1223794437244737854581 := rfl
  have hBridge38 : ((q11EdgeS002G030082F01AtanReduced - ((q11EdgeS002G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082F01AtanReduced * ((q11EdgeS002G030082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082F01AtanDown_exact : rdn q11EdgeS002G030082F01AtanRatio = q11EdgeS002G030082F01AtanDown := by
  have hBridge1 : q11EdgeS002G030082F01AtanRatio = N3.frac (60796600287500000000) (1223794437244737854581) := rfl
  have hInt2 : 0 < (1223794437244737854581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54622383392 : Int) * 1223794437244737854581 ≤ (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1176999358141074481248 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 < ((54622383392 : Int)+1) * 1223794437244737854581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46795079103663373332 rfl
  have hBridge5 : (rdn q11EdgeS002G030082F01AtanRatio) = N3.frac (54622383392) 1099511627776 := root129_rdn_cert (54622383392 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54622383392 : Int) * 34359738368 = (1706949481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082F01AtanRatio) = q11EdgeS002G030082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082F01AtanUp_exact : rup q11EdgeS002G030082F01AtanRatio = q11EdgeS002G030082F01AtanUp := by
  have hBridge1 : q11EdgeS002G030082F01AtanRatio = N3.frac (60796600287500000000) (1223794437244737854581) := rfl
  have hInt2 : 0 < (1223794437244737854581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54622383393 : Int)-1) * 1223794437244737854581 < (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176999358141074481247 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 ≤ (54622383393 : Int) * 1223794437244737854581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46795079103663373333 rfl
  have hBridge5 : (rup q11EdgeS002G030082F01AtanRatio) = N3.frac (54622383393) 1099511627776 := root129_rup_cert (54622383393 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082F01AtanUp = N3.frac (54622383393) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54622383393 : Int) * 1099511627776 = (54622383393 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082F01AtanRatio) = q11EdgeS002G030082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082F01AtanH0 : Rat := ((7940444711640264526303716013004073941192116895200560660398722909978913604780068803288226016137731062365820757 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS002G030082F01AtanH1 : Rat := ((2240465850131937057217204615851560893245646680814798186611317992022647086558051735920123 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS002G030082F01AtanH2 : Rat := ((1138328278327770896183005539470489428782024846360808431062120038837 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS002G030082F01AtanH3 : Rat := ((137721526373580637082564664555257935266809119 : Rat) / (693 * 2 ^ 140))
def q11EdgeS002G030082F01AtanH4 : Rat := ((12960284739115348813415 : Rat) / (99 * 2 ^ 70))
def q11EdgeS002G030082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082F01AtanP1 : Rat := ((2913676530686169361 : Rat) / (1 * 2 ^ 70))
def q11EdgeS002G030082F01AtanP2 : Rat := ((8489510925471392025972423051975148321 : Rat) / (1 * 2 ^ 140))
def q11EdgeS002G030082F01AtanP3 : Rat := ((24735688740549816419438223164012952735362063441300792881 : Rat) / (1 * 2 ^ 210))
def q11EdgeS002G030082F01AtanP4 : Rat := ((72071795753698131134123748939080114568449911275435742062919608989949119041 : Rat) / (1 * 2 ^ 280))
def q11EdgeS002G030082F01AtanP5 : Rat := ((209993899811957363428796209426606027712256615105059553552235086118666123938941050164875902801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS002G030082F01AtanP6 : Rat := ((611854297469362963231032645782448604523208127202922918892087161194368709390788795354481531762136803399260280161 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS002G030082F01AtanH6_exact : hsum (-q11EdgeS002G030082F01AtanDown ^ 2) 6 0 = q11EdgeS002G030082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge8 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (-2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082F01AtanH5_exact : hsum (-q11EdgeS002G030082F01AtanDown ^ 2) 5 1 = q11EdgeS002G030082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge8 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (-2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2913676530686169361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH6)) = q11EdgeS002G030082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F01AtanDown ^ 2) 5 0 q11EdgeS002G030082F01AtanH6 q11EdgeS002G030082F01AtanH5 q11EdgeS002G030082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_27bf3f08f3e79ebd : q11EdgeS002G030082F01AtanH4 = N3.frac (12960284739115348813415) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanH4_exact : hsum (-q11EdgeS002G030082F01AtanDown ^ 2) 4 2 = q11EdgeS002G030082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge8 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (-2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F01AtanH4 = N3.frac (12960284739115348813415) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_27bf3f08f3e79ebd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2913676530686169361 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2913676530686169361 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH5) = N3.frac (-2913676530686169361) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2913676530686169361 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12960284739115348813415 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH5)) = N3.frac (12960284739115348813415) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12960284739115348813415 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12960284739115348813415 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH5)) = q11EdgeS002G030082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F01AtanDown ^ 2) 4 1 q11EdgeS002G030082F01AtanH5 q11EdgeS002G030082F01AtanH4 q11EdgeS002G030082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d333703aaf5ae9c : q11EdgeS002G030082F01AtanH3 = N3.frac (137721526373580637082564664555257935266809119) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanH3_exact : hsum (-q11EdgeS002G030082F01AtanDown ^ 2) 3 3 = q11EdgeS002G030082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge8 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (-2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F01AtanH3 = N3.frac (137721526373580637082564664555257935266809119) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0d333703aaf5ae9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F01AtanH4 = N3.frac (12960284739115348813415) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_27bf3f08f3e79ebd
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2913676530686169361 : Int) * (12960284739115348813415 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-37762077475370515098227465250543078777815 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH4) = N3.frac (-37762077475370515098227465250543078777815) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-37762077475370515098227465250543078777815 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137721526373580637082564664555257935266809119 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH4)) = N3.frac (137721526373580637082564664555257935266809119) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137721526373580637082564664555257935266809119 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137721526373580637082564664555257935266809119 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH4)) = q11EdgeS002G030082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F01AtanDown ^ 2) 3 2 q11EdgeS002G030082F01AtanH4 q11EdgeS002G030082F01AtanH3 q11EdgeS002G030082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_10e5f728174722ed : q11EdgeS002G030082F01AtanH2 = N3.frac (1138328278327770896183005539470489428782024846360808431062120038837) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanH2_exact : hsum (-q11EdgeS002G030082F01AtanDown ^ 2) 2 4 = q11EdgeS002G030082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge8 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (-2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F01AtanH2 = N3.frac (1138328278327770896183005539470489428782024846360808431062120038837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_10e5f728174722ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F01AtanH3 = N3.frac (137721526373580637082564664555257935266809119) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0d333703aaf5ae9c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2913676530686169361 : Int) * (137721526373580637082564664555257935266809119 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-401275979164978206077620808350894234202221704652482847693202959 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH3) = N3.frac (-401275979164978206077620808350894234202221704652482847693202959) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-401275979164978206077620808350894234202221704652482847693202959 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1138328278327770896183005539470489428782024846360808431062120038837 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH3)) = N3.frac (1138328278327770896183005539470489428782024846360808431062120038837) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1138328278327770896183005539470489428782024846360808431062120038837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1138328278327770896183005539470489428782024846360808431062120038837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH3)) = q11EdgeS002G030082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F01AtanDown ^ 2) 2 3 q11EdgeS002G030082F01AtanH3 q11EdgeS002G030082F01AtanH2 q11EdgeS002G030082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a48d01ffdae9e538 : q11EdgeS002G030082F01AtanH1 = N3.frac (2240465850131937057217204615851560893245646680814798186611317992022647086558051735920123) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanH1_exact : hsum (-q11EdgeS002G030082F01AtanDown ^ 2) 1 5 = q11EdgeS002G030082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge8 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (-2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F01AtanH1 = N3.frac (2240465850131937057217204615851560893245646680814798186611317992022647086558051735920123) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a48d01ffdae9e538
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F01AtanH2 = N3.frac (1138328278327770896183005539470489428782024846360808431062120038837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_10e5f728174722ed
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2913676530686169361 : Int) * (1138328278327770896183005539470489428782024846360808431062120038837 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-3316720388780019694773886529603443926333218290422960434525341225787362853964079473157 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH2) = N3.frac (-3316720388780019694773886529603443926333218290422960434525341225787362853964079473157) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-3316720388780019694773886529603443926333218290422960434525341225787362853964079473157 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2240465850131937057217204615851560893245646680814798186611317992022647086558051735920123 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH2)) = N3.frac (2240465850131937057217204615851560893245646680814798186611317992022647086558051735920123) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2240465850131937057217204615851560893245646680814798186611317992022647086558051735920123 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2240465850131937057217204615851560893245646680814798186611317992022647086558051735920123 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH2)) = q11EdgeS002G030082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F01AtanDown ^ 2) 1 4 q11EdgeS002G030082F01AtanH2 q11EdgeS002G030082F01AtanH1 q11EdgeS002G030082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af12705e5c297969 : q11EdgeS002G030082F01AtanH0 = N3.frac (7940444711640264526303716013004073941192116895200560660398722909978913604780068803288226016137731062365820757) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanH0_exact : hsum (-q11EdgeS002G030082F01AtanDown ^ 2) 0 6 = q11EdgeS002G030082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge8 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (-2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F01AtanH0 = N3.frac (7940444711640264526303716013004073941192116895200560660398722909978913604780068803288226016137731062365820757) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_af12705e5c297969
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F01AtanH1 = N3.frac (2240465850131937057217204615851560893245646680814798186611317992022647086558051735920123) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a48d01ffdae9e538
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2913676530686169361 : Int) * (2240465850131937057217204615851560893245646680814798186611317992022647086558051735920123 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-6527992765333261427778389217657308667980792267533433352022418496774160866531056674388270388854441545951403 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH1) = N3.frac (-6527992765333261427778389217657308667980792267533433352022418496774160866531056674388270388854441545951403) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-6527992765333261427778389217657308667980792267533433352022418496774160866531056674388270388854441545951403 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7940444711640264526303716013004073941192116895200560660398722909978913604780068803288226016137731062365820757 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH1)) = N3.frac (7940444711640264526303716013004073941192116895200560660398722909978913604780068803288226016137731062365820757) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7940444711640264526303716013004073941192116895200560660398722909978913604780068803288226016137731062365820757 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7940444711640264526303716013004073941192116895200560660398722909978913604780068803288226016137731062365820757 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082F01AtanDown ^ 2)) * q11EdgeS002G030082F01AtanH1)) = q11EdgeS002G030082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F01AtanDown ^ 2) 0 5 q11EdgeS002G030082F01AtanH1 q11EdgeS002G030082F01AtanH0 q11EdgeS002G030082F01AtanH1_exact hBridge33
theorem q11EdgeS002G030082F01AtanP0_exact : (q11EdgeS002G030082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G030082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aa91b28cf43f23d3 : q11EdgeS002G030082F01AtanP1 = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanP1_exact : (q11EdgeS002G030082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G030082F01AtanP1 = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_aa91b28cf43f23d3
  have hBridge2 : q11EdgeS002G030082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge10 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2913676530686169361 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F01AtanP0 * (q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2913676530686169361 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2913676530686169361 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F01AtanP0 * (q11EdgeS002G030082F01AtanDown ^ 2)) = q11EdgeS002G030082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01AtanDown ^ 2) 0 q11EdgeS002G030082F01AtanP0 q11EdgeS002G030082F01AtanP1 q11EdgeS002G030082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4317f4fc1a37005f : q11EdgeS002G030082F01AtanP2 = N3.frac (8489510925471392025972423051975148321) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanP2_exact : (q11EdgeS002G030082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G030082F01AtanP2 = N3.frac (8489510925471392025972423051975148321) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4317f4fc1a37005f
  have hBridge2 : q11EdgeS002G030082F01AtanP1 = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_aa91b28cf43f23d3
  have hBridge3 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge10 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2913676530686169361 : Int) * (2913676530686169361 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (8489510925471392025972423051975148321 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F01AtanP1 * (q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (8489510925471392025972423051975148321) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8489510925471392025972423051975148321 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (8489510925471392025972423051975148321 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F01AtanP1 * (q11EdgeS002G030082F01AtanDown ^ 2)) = q11EdgeS002G030082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01AtanDown ^ 2) 1 q11EdgeS002G030082F01AtanP1 q11EdgeS002G030082F01AtanP2 q11EdgeS002G030082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1ecfa9eba3ddc5bb : q11EdgeS002G030082F01AtanP3 = N3.frac (24735688740549816419438223164012952735362063441300792881) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanP3_exact : (q11EdgeS002G030082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G030082F01AtanP3 = N3.frac (24735688740549816419438223164012952735362063441300792881) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_1ecfa9eba3ddc5bb
  have hBridge2 : q11EdgeS002G030082F01AtanP2 = N3.frac (8489510925471392025972423051975148321) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4317f4fc1a37005f
  have hBridge3 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge10 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8489510925471392025972423051975148321 : Int) * (2913676530686169361 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (24735688740549816419438223164012952735362063441300792881 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F01AtanP2 * (q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (24735688740549816419438223164012952735362063441300792881) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24735688740549816419438223164012952735362063441300792881 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (24735688740549816419438223164012952735362063441300792881 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F01AtanP2 * (q11EdgeS002G030082F01AtanDown ^ 2)) = q11EdgeS002G030082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01AtanDown ^ 2) 2 q11EdgeS002G030082F01AtanP2 q11EdgeS002G030082F01AtanP3 q11EdgeS002G030082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_28aa627cfd6145c1 : q11EdgeS002G030082F01AtanP4 = N3.frac (72071795753698131134123748939080114568449911275435742062919608989949119041) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanP4_exact : (q11EdgeS002G030082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G030082F01AtanP4 = N3.frac (72071795753698131134123748939080114568449911275435742062919608989949119041) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_28aa627cfd6145c1
  have hBridge2 : q11EdgeS002G030082F01AtanP3 = N3.frac (24735688740549816419438223164012952735362063441300792881) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_1ecfa9eba3ddc5bb
  have hBridge3 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge10 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24735688740549816419438223164012952735362063441300792881 : Int) * (2913676530686169361 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (72071795753698131134123748939080114568449911275435742062919608989949119041 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F01AtanP3 * (q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (72071795753698131134123748939080114568449911275435742062919608989949119041) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72071795753698131134123748939080114568449911275435742062919608989949119041 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (72071795753698131134123748939080114568449911275435742062919608989949119041 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F01AtanP3 * (q11EdgeS002G030082F01AtanDown ^ 2)) = q11EdgeS002G030082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01AtanDown ^ 2) 3 q11EdgeS002G030082F01AtanP3 q11EdgeS002G030082F01AtanP4 q11EdgeS002G030082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1364cb1250bb8405 : q11EdgeS002G030082F01AtanP5 = N3.frac (209993899811957363428796209426606027712256615105059553552235086118666123938941050164875902801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanP5_exact : (q11EdgeS002G030082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G030082F01AtanP5 = N3.frac (209993899811957363428796209426606027712256615105059553552235086118666123938941050164875902801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_1364cb1250bb8405
  have hBridge2 : q11EdgeS002G030082F01AtanP4 = N3.frac (72071795753698131134123748939080114568449911275435742062919608989949119041) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_28aa627cfd6145c1
  have hBridge3 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge10 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72071795753698131134123748939080114568449911275435742062919608989949119041 : Int) * (2913676530686169361 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (209993899811957363428796209426606027712256615105059553552235086118666123938941050164875902801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F01AtanP4 * (q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (209993899811957363428796209426606027712256615105059553552235086118666123938941050164875902801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209993899811957363428796209426606027712256615105059553552235086118666123938941050164875902801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (209993899811957363428796209426606027712256615105059553552235086118666123938941050164875902801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F01AtanP4 * (q11EdgeS002G030082F01AtanDown ^ 2)) = q11EdgeS002G030082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01AtanDown ^ 2) 4 q11EdgeS002G030082F01AtanP4 q11EdgeS002G030082F01AtanP5 q11EdgeS002G030082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_402e3789e7a8d160 : q11EdgeS002G030082F01AtanP6 = N3.frac (611854297469362963231032645782448604523208127202922918892087161194368709390788795354481531762136803399260280161) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanP6_exact : (q11EdgeS002G030082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G030082F01AtanP6 = N3.frac (611854297469362963231032645782448604523208127202922918892087161194368709390788795354481531762136803399260280161) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_402e3789e7a8d160
  have hBridge2 : q11EdgeS002G030082F01AtanP5 = N3.frac (209993899811957363428796209426606027712256615105059553552235086118666123938941050164875902801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_1364cb1250bb8405
  have hBridge3 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1706949481 : Int) * (1706949481 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2913676530686169361 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F01AtanDown ^ 2) = (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanDown) := pow_two q11EdgeS002G030082F01AtanDown
  have hBridge10 : (q11EdgeS002G030082F01AtanDown ^ 2) = N3.frac (2913676530686169361) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (209993899811957363428796209426606027712256615105059553552235086118666123938941050164875902801 : Int) * (2913676530686169361 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (611854297469362963231032645782448604523208127202922918892087161194368709390788795354481531762136803399260280161 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F01AtanP5 * (q11EdgeS002G030082F01AtanDown ^ 2)) = N3.frac (611854297469362963231032645782448604523208127202922918892087161194368709390788795354481531762136803399260280161) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (611854297469362963231032645782448604523208127202922918892087161194368709390788795354481531762136803399260280161 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (611854297469362963231032645782448604523208127202922918892087161194368709390788795354481531762136803399260280161 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F01AtanP5 * (q11EdgeS002G030082F01AtanDown ^ 2)) = q11EdgeS002G030082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F01AtanDown ^ 2) 5 q11EdgeS002G030082F01AtanP5 q11EdgeS002G030082F01AtanP6 q11EdgeS002G030082F01AtanP5_exact hBridge19
def q11EdgeS002G030082F01AtanSeries : QI := ⟨((208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839 : Rat) / (45045 * 2 ^ 455)), ((208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS002G030082F01AtanShifted : QI := ⟨((208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839 : Rat) / (45045 * 2 ^ 455)), ((208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS002G030082F01AtanPositive : QI := ⟨((121590356352711338518249462205996007629421624538785539584540450277812630894241641906405971045075534096495758337815278916673924500491735358517995614358036851 : Rat) / (859165191650390625 * 2 ^ 455)), ((121590356352784037060296739166017996324631048610735051963180976875161477903310084766149664933396239865878938931405983041851545585163948918643351951398575757 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS002G030082F01AtanValue : QI := ⟨((418132828003 : Rat) / 274877906944), ((836265656007 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2d90cfcb1c3cbab5 : q11EdgeS002G030082F01AtanSeries.lo = N3.frac (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_582979c5c39b6b0a : q11EdgeS002G030082F01AtanSeries.hi = N3.frac (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanSeries_exact : atser q11EdgeS002G030082F01AtanRatio = q11EdgeS002G030082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082F01AtanRatio q11EdgeS002G030082F01AtanDown q11EdgeS002G030082F01AtanUp q11EdgeS002G030082F01AtanH0 q11EdgeS002G030082F01AtanP6 q11EdgeS002G030082F01AtanSeries
    q11EdgeS002G030082F01AtanDown_exact q11EdgeS002G030082F01AtanUp_exact q11EdgeS002G030082F01AtanH0_exact q11EdgeS002G030082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F01AtanDown = N3.frac (1706949481) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G030082F01AtanUp = N3.frac (54622383393) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082F01AtanH0 = N3.frac (7940444711640264526303716013004073941192116895200560660398722909978913604780068803288226016137731062365820757) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_af12705e5c297969
  have hBridge7 : q11EdgeS002G030082F01AtanP6 = N3.frac (611854297469362963231032645782448604523208127202922918892087161194368709390788795354481531762136803399260280161) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_402e3789e7a8d160
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1706949481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1706949481 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G030082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1706949481 : Int) * (7940444711640264526303716013004073941192116895200560660398722909978913604780068803288226016137731062365820757 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (13553937979443544191876838896768693264803508455553928410176617324251316298623177562917128491656997661422916373300177117 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanH0) = N3.frac (13553937979443544191876838896768693264803508455553928410176617324251316298623177562917128491656997661422916373300177117) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1706949481 : Int) * (611854297469362963231032645782448604523208127202922918892087161194368709390788795354481531762136803399260280161 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (1044404375512948723487833257812407484400064365184011258085853274807491008617246760410947461665464432013366371004733546441 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanP6) = N3.frac (1044404375512948723487833257812407484400064365184011258085853274807491008617246760410947461665464432013366371004733546441) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1044404375512948723487833257812407484400064365184011258085853274807491008617246760410947461665464432013366371004733546441 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (1044404375512948723487833257812407484400064365184011258085853274807491008617246760410947461665464432013366371004733546441 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanP6) / (13 : Rat)) = N3.frac (1044404375512948723487833257812407484400064365184011258085853274807491008617246760410947461665464432013366371004733546441) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((13553937979443544191876838896768693264803508455553928410176617324251316298623177562917128491656997661422916373300177117 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (1044404375512948723487833257812407484400064365184011258085853274807491008617246760410947461665464432013366371004733546441 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanH0) - ((q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanP6) / (13 : Rat))) = N3.frac (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((13553937979443544191876838896768693264803508455553928410176617324251316298623177562917128491656997661422916373300177117 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (1044404375512948723487833257812407484400064365184011258085853274807491008617246760410947461665464432013366371004733546441 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (208021652881308878647932695549279064088949233120150522651483644475741142445391978718790482747412008364228494596016153573656152784323109549969 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanH0) + ((q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanP6) / (13 : Rat))) = N3.frac (208021652881308878647932695549279064088949233120150522651483644475741142445391978718790482747412008364228494596016153573656152784323109549969) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54622383393 : Int) * 34359738368 - (1706949481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS002G030082F01AtanUp - q11EdgeS002G030082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((208021652881308878647932695549279064088949233120150522651483644475741142445391978718790482747412008364228494596016153573656152784323109549969 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanH0) + ((q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G030082F01AtanUp - q11EdgeS002G030082F01AtanDown)) = N3.frac (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G030082F01AtanSeries.lo = N3.frac (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2d90cfcb1c3cbab5
  have hBridge52 : q11EdgeS002G030082F01AtanSeries.hi = N3.frac (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_582979c5c39b6b0a
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanH0) - ((q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanP6) / (13 : Rat))) = q11EdgeS002G030082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanH0) + ((q11EdgeS002G030082F01AtanDown * q11EdgeS002G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G030082F01AtanUp - q11EdgeS002G030082F01AtanDown)) = q11EdgeS002G030082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ab5f8a143c18b446 : q11EdgeS002G030082F01AtanShifted.lo = N3.frac (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3d317c7bb285ab2 : q11EdgeS002G030082F01AtanShifted.hi = N3.frac (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanShifted_exact : atanS q11EdgeS002G030082F01AtanReduced = q11EdgeS002G030082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082F01AtanReduced q11EdgeS002G030082F01AtanRatio q11EdgeS002G030082F01AtanIndex q11EdgeS002G030082F01AtanSeries q11EdgeS002G030082F01AtanShifted
    q11EdgeS002G030082F01AtanIndex_exact q11EdgeS002G030082F01AtanRatio_exact q11EdgeS002G030082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F01AtanSeries.lo = N3.frac (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2d90cfcb1c3cbab5
  have hBridge5 : q11EdgeS002G030082F01AtanSeries.hi = N3.frac (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_582979c5c39b6b0a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G030082F01AtanSeries.lo) = N3.frac (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G030082F01AtanSeries.hi) = N3.frac (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G030082F01AtanShifted.lo = N3.frac (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ab5f8a143c18b446
  have hBridge17 : q11EdgeS002G030082F01AtanShifted.hi = N3.frac (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c3d317c7bb285ab2
  have hInt18 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G030082F01AtanSeries.lo) = q11EdgeS002G030082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G030082F01AtanSeries.hi) = q11EdgeS002G030082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G030082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1ed0c8c1cc3cb2ed : q11EdgeS002G030082F01AtanPositive.lo = N3.frac (121590356352711338518249462205996007629421624538785539584540450277812630894241641906405971045075534096495758337815278916673924500491735358517995614358036851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2d06364b33c7101 : q11EdgeS002G030082F01AtanPositive.hi = N3.frac (121590356352784037060296739166017996324631048610735051963180976875161477903310084766149664933396239865878938931405983041851545585163948918643351951398575757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F01AtanPositive_exact : atanP q11EdgeS002G030082F01AtanMagnitude = q11EdgeS002G030082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082F01AtanMagnitude q11EdgeS002G030082F01AtanReduced q11EdgeS002G030082F01AtanShifted q11EdgeS002G030082F01AtanPositive
    q11EdgeS002G030082F01AtanReduced_exact q11EdgeS002G030082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F01AtanMagnitude = N3.frac (1223794437244737854581) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (1 : Int) * 60796600287500000000 < (1223794437244737854581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162997836957237854580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082F01AtanShifted.lo = N3.frac (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ab5f8a143c18b446
  have hBridge24 : q11EdgeS002G030082F01AtanShifted.hi = N3.frac (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c3d317c7bb285ab2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (208021652885120368710544759311172059295392263070751545236331778558643799083233336653669157252717051306213387396779001080301551462699456624529 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (121590356352711338518249462205996007629421624538785539584540450277812630894241641906405971045075534096495758337815278916673924500491735358517995614358036851 : Int) * 100000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082F01AtanShifted.hi) = N3.frac (121590356352711338518249462205996007629421624538785539584540450277812630894241641906405971045075534096495758337815278916673924500491735358517995614358036851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (208021652881308871410210373244544410318264756480166655759037593750543123910428784302877793029891958716362585254347639721027201721519632713839 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (121590356352784037060296739166017996324631048610735051963180976875161477903310084766149664933396239865878938931405983041851545585163948918643351951398575757 : Int) * 200000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082F01AtanShifted.lo) = N3.frac (121590356352784037060296739166017996324631048610735051963180976875161477903310084766149664933396239865878938931405983041851545585163948918643351951398575757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082F01AtanPositive.lo = N3.frac (121590356352711338518249462205996007629421624538785539584540450277812630894241641906405971045075534096495758337815278916673924500491735358517995614358036851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1ed0c8c1cc3cb2ed
  have hBridge46 : q11EdgeS002G030082F01AtanPositive.hi = N3.frac (121590356352784037060296739166017996324631048610735051963180976875161477903310084766149664933396239865878938931405983041851545585163948918643351951398575757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a2d06364b33c7101
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (121590356352711338518249462205996007629421624538785539584540450277812630894241641906405971045075534096495758337815278916673924500491735358517995614358036851 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (121590356352711338518249462205996007629421624538785539584540450277812630894241641906405971045075534096495758337815278916673924500491735358517995614358036851 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082F01AtanShifted.hi) = q11EdgeS002G030082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (121590356352784037060296739166017996324631048610735051963180976875161477903310084766149664933396239865878938931405983041851545585163948918643351951398575757 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (121590356352784037060296739166017996324631048610735051963180976875161477903310084766149664933396239865878938931405983041851545585163948918643351951398575757 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082F01AtanShifted.lo) = q11EdgeS002G030082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082F01AtanValue_exact : atanI q11EdgeS002G030082F01AtanArgument = q11EdgeS002G030082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082F01AtanArgument q11EdgeS002G030082F01AtanMagnitude q11EdgeS002G030082F01AtanPositive q11EdgeS002G030082F01AtanValue
    q11EdgeS002G030082F01AtanMagnitude_exact q11EdgeS002G030082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F01AtanArgument = N3.frac (1223794437244737854581) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (0 : Int) * 60796600287500000000 ≤ (1223794437244737854581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223794437244737854581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082F01AtanPositive.lo = N3.frac (121590356352711338518249462205996007629421624538785539584540450277812630894241641906405971045075534096495758337815278916673924500491735358517995614358036851) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1ed0c8c1cc3cb2ed
  have hBridge10 : q11EdgeS002G030082F01AtanPositive.hi = N3.frac (121590356352784037060296739166017996324631048610735051963180976875161477903310084766149664933396239865878938931405983041851545585163948918643351951398575757) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a2d06364b33c7101
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1672531312012 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (121590356352711338518249462205996007629421624538785539584540450277812630894241641906405971045075534096495758337815278916673924500491735358517995614358036851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 79213487932430357021553973842791457550468557259243273715413119971987161827012220080630141976275268129273253806185200057923553721283530531634255310803173376 rfl
  have hInt13 : (121590356352711338518249462205996007629421624538785539584540450277812630894241641906405971045075534096495758337815278916673924500491735358517995614358036851 : Int) * 1099511627776 < ((1672531312012 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 719252145439790402260212989032673919159799899351067166861601761635632931454599880864672182419750939780817936378911233619576479793000668365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS002G030082F01AtanPositive.lo) = N3.frac (1672531312012) 1099511627776 := root129_rdn_cert (1672531312012 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1672531312014 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (121590356352784037060296739166017996324631048610735051963180976875161477903310084766149664933396239865878938931405983041851545585163948918643351951398575757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 79213640157903679459817454033351520645526697229155985845991699295997009178978729417697283437235606995308187439665312701664678410737592083114070347121426431 rfl
  have hInt17 : (121590356352784037060296739166017996324631048610735051963180976875161477903310084766149664933396239865878938931405983041851545585163948918643351951398575757 : Int) * 1099511627776 ≤ (1672531312014 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 719099919966467963996732798472610824101659929438355036283022437625785579488090543797530721459412073745884302898798589878451790338939116885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS002G030082F01AtanPositive.hi) = N3.frac (1672531312014) 1099511627776 := root129_rup_cert (1672531312014 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082F01AtanValue.lo = N3.frac (418132828003) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G030082F01AtanValue.hi = N3.frac (836265656007) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672531312012 : Int) * 274877906944 = (418132828003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082F01AtanPositive.lo) = q11EdgeS002G030082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672531312014 : Int) * 549755813888 = (836265656007 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082F01AtanPositive.hi) = q11EdgeS002G030082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082F01 : EV := ⟨⟨((1858411240693 : Rat) / 1099511627776), ((1858411240699 : Rat) / 1099511627776)⟩, ⟨((2988797872025 : Rat) / 2199023255552), ((2988797872027 : Rat) / 2199023255552)⟩, ⟨((418132828003 : Rat) / 274877906944), ((836265656007 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G030082F01AtU_exact : edge q11EdgeS002G030082F01U q11EdgeS002G030082Y = q11EdgeS002G030082F01 := by
  refine q11Edge082_exact q11EdgeS002G030082F01U q11EdgeS002G030082Y q11EdgeS002G030082F01LogArgument q11EdgeS002G030082F01AtanArgument q11EdgeS002G030082F01LogValue q11EdgeS002G030082F01AtanValue q11EdgeS002G030082F01
    q11EdgeS002G030082F01LogArgument_exact q11EdgeS002G030082F01AtanArgument_exact q11EdgeS002G030082F01LogValue_exact q11EdgeS002G030082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F01U = N3.frac (1223794437244737854581) (314755472843930845000) := rfl
  have hBridge5 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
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
  have hInt17 : 0 < (314755472843930845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314755472843930844999 rfl
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (1223794437244737854581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223794437244737854581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082F01LogValue.lo = N3.frac (2988797872025) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G030082F01LogValue.hi = N3.frac (2988797872027) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2988797872025 : Int) * (2199023255552 : Int) = (2988797872025 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.lo) = N3.frac (2988797872025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2988797872027 : Int) * (2199023255552 : Int) = (2988797872027 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.hi) = N3.frac (2988797872027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082F01AtanValue.lo = N3.frac (418132828003) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G030082F01AtanValue.hi = N3.frac (836265656007) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2988797872025 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (789774616473 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.lo) - (1 : Rat)) = N3.frac (789774616473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1223794437244737854581 : Int) * (789774616473 : Int) * (692154604596069934776650301440000 : Int) = (966521782316753705939134121112813 : Int) * 314755472843930845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.lo) - (1 : Rat))) = N3.frac (966521782316753705939134121112813) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540745784840679636544258048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (418132828003 : Int) * (540745784840679636544258048 : Int) = (158881590069877361567890625 : Int) * 62951094568786169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082F01AtanValue.lo) = N3.frac (158881590069877361567890625) (540745784840679636544258048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540745784840679636544258048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((966521782316753705939134121112813 : Int) * 540745784840679636544258048 + (158881590069877361567890625 : Int) * 692154604596069934776650301440000) * (692154604596069934776650301440000 : Int) = (1169890217606196728746034121112813 : Int) * 692154604596069934776650301440000 * 540745784840679636544258048 := rfl
  have hBridge57 : ((q11EdgeS002G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F01AtanValue.lo)) = N3.frac (1169890217606196728746034121112813) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2988797872027 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (789774616475 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.hi) - (1 : Rat)) = N3.frac (789774616475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27686184183842797391066012057600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1223794437244737854581 : Int) * (789774616475 : Int) * (27686184183842797391066012057600 : Int) = (38660871292768051792544943872879 : Int) * 314755472843930845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.hi) - (1 : Rat))) = N3.frac (38660871292768051792544943872879) (27686184183842797391066012057600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (836265656007 : Int) * (1081491569681359273088516096 : Int) = (317763180140134701887578125 : Int) * 62951094568786169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082F01AtanValue.hi) = N3.frac (317763180140134701887578125) (1081491569681359273088516096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27686184183842797391066012057600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27686184183842797391066012057600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((38660871292768051792544943872879 : Int) * 1081491569681359273088516096 + (317763180140134701887578125 : Int) * 27686184183842797391066012057600) * (27686184183842797391066012057600 : Int) = (46795608704355500160866943872879 : Int) * 27686184183842797391066012057600 * 1081491569681359273088516096 := rfl
  have hBridge77 : ((q11EdgeS002G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F01AtanValue.hi)) = N3.frac (46795608704355500160866943872879) (27686184183842797391066012057600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692154604596069934776650301440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1858411240693 : Int) * 692154604596069934776650301440000 ≤ (1169890217606196728746034121112813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 653051767968033263483705662373888 rfl
  have hInt80 : (1169890217606196728746034121112813 : Int) * 1099511627776 < ((1858411240693 : Int)+1) * 692154604596069934776650301440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39102836628036671292944639066111 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F01AtanValue.lo))) = N3.frac (1858411240693) 1099511627776 := root129_rdn_cert (1858411240693 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27686184183842797391066012057600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1858411240699 : Int)-1) * 27686184183842797391066012057600 < (46795608704355500160866943872879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6032697931418344236175069282303 rfl
  have hInt84 : (46795608704355500160866943872879 : Int) * 1099511627776 ≤ (1858411240699 : Int) * 27686184183842797391066012057600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21653486252424453154890942775296 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F01AtanValue.hi))) = N3.frac (1858411240699) 1099511627776 := root129_rup_cert (1858411240699 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082F01.g.lo = N3.frac (1858411240693) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1858411240693 : Int) * 1099511627776 = (1858411240693 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F01AtanValue.lo))) = q11EdgeS002G030082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082F01.g.hi = N3.frac (1858411240699) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1858411240699 : Int) * 1099511627776 = (1858411240699 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F01AtanValue.hi))) = q11EdgeS002G030082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082F01.l.lo = N3.frac (2988797872025) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2988797872025 : Int) * 2199023255552 = (2988797872025 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.lo) = q11EdgeS002G030082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082F01.l.hi = N3.frac (2988797872027) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2988797872027 : Int) * 2199023255552 = (2988797872027 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F01LogValue.hi) = q11EdgeS002G030082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082F01.a.lo = N3.frac (418132828003) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (418132828003 : Int) * 274877906944 = (418132828003 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G030082F01AtanValue.lo = q11EdgeS002G030082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082F01.a.hi = N3.frac (836265656007) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (836265656007 : Int) * 549755813888 = (836265656007 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G030082F01AtanValue.hi = q11EdgeS002G030082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082F01_exact : edge (q11EdgeS002G030082X + frequencyEdge 1) q11EdgeS002G030082Y = q11EdgeS002G030082F01 := by
  rw [q11EdgeS002G030082F01U_exact]
  exact q11EdgeS002G030082F01AtU_exact

end Li2Lean.P0.Q11Data
end
