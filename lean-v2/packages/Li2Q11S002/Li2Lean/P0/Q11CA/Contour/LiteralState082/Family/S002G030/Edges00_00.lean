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
def q11EdgeS002G030082P00U : Rat := ((672972359767858875831 : Rat) / 314755472843930845000)
def q11EdgeS002G030082P00LogArgument : Rat := ((456588023618038524766415813850447075940561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082P00AtanArgument : Rat := ((672972359767858875831 : Rat) / 60796600287500000000)
theorem q11EdgeS002G030082P00U_exact : q11EdgeS002G030082X - pinnedEdge 0 = q11EdgeS002G030082P00U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 32 - (8 : Int) * 314755472843930845000) * (314755472843930845000 : Int) = (672972359767858875831 : Int) * 314755472843930845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G030082X - pinnedEdge 0) = N3.frac (672972359767858875831) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082P00U = N3.frac (672972359767858875831) (314755472843930845000) := rfl
  have hInt9 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (672972359767858875831 : Int) * 314755472843930845000 = (672972359767858875831 : Int) * 314755472843930845000 := rfl
  have hBridge12 : (q11EdgeS002G030082X - pinnedEdge 0) = q11EdgeS002G030082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082P00LogArgument_exact : q11EdgeS002G030082P00U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082P00LogArgument := by
  have hBridge1 : q11EdgeS002G030082P00U = N3.frac (672972359767858875831) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (672972359767858875831 : Int) * (672972359767858875831 : Int) * (99071007685206487618886951142414025000000 : Int) = (452891797011520479683759563850447075940561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082P00U * q11EdgeS002G030082P00U) = N3.frac (452891797011520479683759563850447075940561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00U ^ 2) = (q11EdgeS002G030082P00U * q11EdgeS002G030082P00U) := pow_two q11EdgeS002G030082P00U
  have hBridge8 : (q11EdgeS002G030082P00U ^ 2) = N3.frac (452891797011520479683759563850447075940561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((452891797011520479683759563850447075940561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (456588023618038524766415813850447075940561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082P00U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (456588023618038524766415813850447075940561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082P00LogArgument = N3.frac (456588023618038524766415813850447075940561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (456588023618038524766415813850447075940561 : Int) * 99071007685206487618886951142414025000000 = (456588023618038524766415813850447075940561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082P00U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082P00AtanArgument_exact : q11EdgeS002G030082P00U / q11EdgeS002G030082Y = q11EdgeS002G030082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G030082P00U = N3.frac (672972359767858875831) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (672972359767858875831 : Int) * 62951094568786169 * (60796600287500000000 : Int) = (672972359767858875831 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082P00U / q11EdgeS002G030082Y) = N3.frac (672972359767858875831) (60796600287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082P00AtanArgument = N3.frac (672972359767858875831) (60796600287500000000) := rfl
  have hInt10 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (672972359767858875831 : Int) * 60796600287500000000 = (672972359767858875831 : Int) * 60796600287500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082P00U / q11EdgeS002G030082Y) = q11EdgeS002G030082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082P00LogK : Int := 2
def q11EdgeS002G030082P00LogDown : Rat := ((316707085151 : Rat) / 274877906944)
def q11EdgeS002G030082P00LogUp : Rat := ((1266828340605 : Rat) / 1099511627776)
def q11EdgeS002G030082P00LogY : Rat := ((41829178207 : Rat) / 591584992095)
theorem q11EdgeS002G030082P00LogK_exact : logRed q11EdgeS002G030082P00LogArgument = q11EdgeS002G030082P00LogK := by
  have hBridge1 : q11EdgeS002G030082P00LogArgument = N3.frac (456588023618038524766415813850447075940561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (36826924988896481826796908548856847917041 : Int) * 456588023618038524766415813850447075940561 + (-169724052368963789704811995307878411846591 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082P00LogArgument.num = (456588023618038524766415813850447075940561 : Int) ∧ q11EdgeS002G030082P00LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (36826924988896481826796908548856847917041) (-169724052368963789704811995307878411846591) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 456588023618038524766415813850447075940561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (456588023618038524766415813850447075940561 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 456588023618038524766415813850447075940561 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99071007685206487618886951142414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99071007685206487618886951142414025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99071007685206487618886951142414025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (396284030740825950475547804569656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (456588023618038524766415813850447075940561 : Int) * 1 * (396284030740825950475547804569656100000000 : Int) = (456588023618038524766415813850447075940561 : Int) * 99071007685206487618886951142414025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082P00LogArgument / pow2z (2 : Int)) = N3.frac (456588023618038524766415813850447075940561) (396284030740825950475547804569656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (396284030740825950475547804569656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396284030740825950475547804569656099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (456588023618038524766415813850447075940561 : Int) * 3 ≤ (4 : Int) * 396284030740825950475547804569656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215372052109188227602943776727283172178317 rfl
  have hBridge42 : (q11EdgeS002G030082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (396284030740825950475547804569656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396284030740825950475547804569656099999999 rfl
  have hInt45 : (2 : Int) * 396284030740825950475547804569656100000000 ≤ (456588023618038524766415813850447075940561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577196009372463673348151832412029027821683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G030082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G030082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 456588023618038524766415813850447075940561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G030082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G030082P00LogDown_exact : rdn (q11EdgeS002G030082P00LogArgument / pow2z q11EdgeS002G030082P00LogK) = q11EdgeS002G030082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G030082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P00LogArgument = N3.frac (456588023618038524766415813850447075940561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396284030740825950475547804569656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (456588023618038524766415813850447075940561 : Int) * 1 * (396284030740825950475547804569656100000000 : Int) = (456588023618038524766415813850447075940561 : Int) * 99071007685206487618886951142414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P00LogArgument / pow2z q11EdgeS002G030082P00LogK) = N3.frac (456588023618038524766415813850447075940561) (396284030740825950475547804569656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396284030740825950475547804569656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1266828340604 : Int) * 396284030740825950475547804569656100000000 ≤ (456588023618038524766415813850447075940561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31207604880231723120145198799426932622336 rfl
  have hInt18 : (456588023618038524766415813850447075940561 : Int) * 1099511627776 < ((1266828340604 : Int)+1) * 396284030740825950475547804569656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365076425860594227355402605770229167377663 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082P00LogArgument / pow2z q11EdgeS002G030082P00LogK)) = N3.frac (1266828340604) 1099511627776 := root129_rdn_cert (1266828340604 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P00LogDown = N3.frac (316707085151) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1266828340604 : Int) * 274877906944 = (316707085151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082P00LogArgument / pow2z q11EdgeS002G030082P00LogK)) = q11EdgeS002G030082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P00LogUp_exact : rup (q11EdgeS002G030082P00LogArgument / pow2z q11EdgeS002G030082P00LogK) = q11EdgeS002G030082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G030082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G030082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P00LogArgument = N3.frac (456588023618038524766415813850447075940561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396284030740825950475547804569656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (456588023618038524766415813850447075940561 : Int) * 1 * (396284030740825950475547804569656100000000 : Int) = (456588023618038524766415813850447075940561 : Int) * 99071007685206487618886951142414025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P00LogArgument / pow2z q11EdgeS002G030082P00LogK) = N3.frac (456588023618038524766415813850447075940561) (396284030740825950475547804569656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396284030740825950475547804569656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1266828340605 : Int)-1) * 396284030740825950475547804569656100000000 < (456588023618038524766415813850447075940561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31207604880231723120145198799426932622335 rfl
  have hInt18 : (456588023618038524766415813850447075940561 : Int) * 1099511627776 ≤ (1266828340605 : Int) * 396284030740825950475547804569656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365076425860594227355402605770229167377664 rfl
  have hBridge19 : (rup (q11EdgeS002G030082P00LogArgument / pow2z q11EdgeS002G030082P00LogK)) = N3.frac (1266828340605) 1099511627776 := root129_rup_cert (1266828340605 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082P00LogUp = N3.frac (1266828340605) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1266828340605 : Int) * 1099511627776 = (1266828340605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082P00LogArgument / pow2z q11EdgeS002G030082P00LogK)) = q11EdgeS002G030082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082P00LogY_exact : logCoordinate q11EdgeS002G030082P00LogDown = q11EdgeS002G030082P00LogY := by
  have hBridge1 : q11EdgeS002G030082P00LogDown = N3.frac (316707085151) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((316707085151 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (41829178207 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082P00LogDown - (1 : Rat)) = N3.frac (41829178207) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((316707085151 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (591584992095 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082P00LogDown + (1 : Rat)) = N3.frac (591584992095) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41829178207 : Int) * 274877906944 * (591584992095 : Int) = (41829178207 : Int) * 274877906944 * (591584992095 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082P00LogDown - (1 : Rat)) / (q11EdgeS002G030082P00LogDown + (1 : Rat))) = N3.frac (41829178207) (591584992095) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082P00LogDown = ((q11EdgeS002G030082P00LogDown - (1 : Rat)) / (q11EdgeS002G030082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082P00LogDown = N3.frac (41829178207) (591584992095) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt23 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41829178207 : Int) * 591584992095 = (41829178207 : Int) * 591584992095 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082P00LogDown = q11EdgeS002G030082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082P00LogH0 : Rat := ((134979019760174082060368207296875688282441820636636693050502321261638488481121668314113853737328271427385988002880194356 : Rat) / 134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375)
def q11EdgeS002G030082P00LogH1 : Rat := ((128733284945325336289687919776521110664479221707358184216895543264206506919316097027684689929669 : Rat) / 385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375)
def q11EdgeS002G030082P00LogH2 : Rat := ((220829207110983612146015611870526677938871037299506184441680730717425056 : Rat) / 1100201816357823306886500411463612361171918349738989611497160463291859375)
def q11EdgeS002G030082P00LogH3 : Rat := ((450850310930580787997480538109592416471351441469 : Rat) / 3143678043919557194023789797402673858650799899375)
def q11EdgeS002G030082P00LogH4 : Rat := ((143164738997692963370108 : Rat) / 1283233610530817779126425)
def q11EdgeS002G030082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P00LogP1 : Rat := ((1749680149472963734849 : Rat) / 349972802872041212489025)
def q11EdgeS002G030082P00LogP2 : Rat := ((3061380625459732717348084319484315177052801 : Rat) / 122480962750112617948978823275428851635745450625)
def q11EdgeS002G030082P00LogP3 : Rat := ((5356436910348020348801573860634109796667380482361296461436762049 : Rat) / 42865005832122985982590925121958923162542273366454140707681576491890625)
def q11EdgeS002G030082P00LogP4 : Rat := ((9372051333940224292347407604471438537850182370693749310786772516978723980324341945601 : Rat) / 15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625)
def q11EdgeS002G030082P00LogP5 : Rat := ((16398092178836820799024752693776707597183804953441986432725140121945070376020573242910587531528640145949249 : Rat) / 5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625)
def q11EdgeS002G030082P00LogP6 : Rat := ((28691416374538646183624767149563452572217197055731957909583170105681997454463162410188049116871520478608580922396378265446678401 : Rat) / 1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625)
theorem q11EdgeS002G030082P00LogH6_exact : hsum (q11EdgeS002G030082P00LogY ^ 2) 6 0 = q11EdgeS002G030082P00LogH6 := by
  have hBridge1 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt2 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge6 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge8 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082P00LogH5_exact : hsum (q11EdgeS002G030082P00LogY ^ 2) 5 1 = q11EdgeS002G030082P00LogH5 := by
  have hBridge1 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt2 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge6 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge8 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1749680149472963734849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 349972802872041212489025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH6)) = q11EdgeS002G030082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 5 0 q11EdgeS002G030082P00LogH6 q11EdgeS002G030082P00LogH5 q11EdgeS002G030082P00LogH6_exact hBridge32
theorem q11EdgeS002G030082P00LogH4_exact : hsum (q11EdgeS002G030082P00LogY ^ 2) 4 2 = q11EdgeS002G030082P00LogH4 := by
  have hBridge1 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt2 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge6 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge8 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P00LogH4 = N3.frac (143164738997692963370108) (1283233610530817779126425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3849700831592453337379275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1749680149472963734849 : Int) * (1 : Int) * (3849700831592453337379275 : Int) = (1749680149472963734849 : Int) * 349972802872041212489025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH5) = N3.frac (1749680149472963734849) (3849700831592453337379275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3849700831592453337379275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1283233610530817779126425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3849700831592453337379275 + (1749680149472963734849 : Int) * 9) * (1283233610530817779126425 : Int) = (143164738997692963370108 : Int) * 9 * 3849700831592453337379275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH5)) = N3.frac (143164738997692963370108) (1283233610530817779126425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1283233610530817779126425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1283233610530817779126425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143164738997692963370108 : Int) * 1283233610530817779126425 = (143164738997692963370108 : Int) * 1283233610530817779126425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH5)) = q11EdgeS002G030082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 4 1 q11EdgeS002G030082P00LogH5 q11EdgeS002G030082P00LogH4 q11EdgeS002G030082P00LogH5_exact hBridge32
theorem q11EdgeS002G030082P00LogH3_exact : hsum (q11EdgeS002G030082P00LogY ^ 2) 3 3 = q11EdgeS002G030082P00LogH3 := by
  have hBridge1 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt2 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge6 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge8 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P00LogH3 = N3.frac (450850310930580787997480538109592416471351441469) (3143678043919557194023789797402673858650799899375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P00LogH4 = N3.frac (143164738997692963370108) (1283233610530817779126425) := rfl
  have hInt19 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1283233610530817779126425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (449096863417079599146255685343239122664399985625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1749680149472963734849 : Int) * (143164738997692963370108 : Int) * (449096863417079599146255685343239122664399985625 : Int) = (250492501928741264460693252336184829564493692 : Int) * 349972802872041212489025 * 1283233610530817779126425 := rfl
  have hBridge23 : ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH4) = N3.frac (250492501928741264460693252336184829564493692) (449096863417079599146255685343239122664399985625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (449096863417079599146255685343239122664399985625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3143678043919557194023789797402673858650799899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 449096863417079599146255685343239122664399985625 + (250492501928741264460693252336184829564493692 : Int) * 7) * (3143678043919557194023789797402673858650799899375 : Int) = (450850310930580787997480538109592416471351441469 : Int) * 7 * 449096863417079599146255685343239122664399985625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH4)) = N3.frac (450850310930580787997480538109592416471351441469) (3143678043919557194023789797402673858650799899375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3143678043919557194023789797402673858650799899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3143678043919557194023789797402673858650799899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (450850310930580787997480538109592416471351441469 : Int) * 3143678043919557194023789797402673858650799899375 = (450850310930580787997480538109592416471351441469 : Int) * 3143678043919557194023789797402673858650799899375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH4)) = q11EdgeS002G030082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 3 2 q11EdgeS002G030082P00LogH4 q11EdgeS002G030082P00LogH3 q11EdgeS002G030082P00LogH4_exact hBridge32
theorem q11EdgeS002G030082P00LogH2_exact : hsum (q11EdgeS002G030082P00LogY ^ 2) 2 4 = q11EdgeS002G030082P00LogH2 := by
  have hBridge1 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt2 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge6 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge8 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P00LogH2 = N3.frac (220829207110983612146015611870526677938871037299506184441680730717425056) (1100201816357823306886500411463612361171918349738989611497160463291859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P00LogH3 = N3.frac (450850310930580787997480538109592416471351441469) (3143678043919557194023789797402673858650799899375) := rfl
  have hInt19 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3143678043919557194023789797402673858650799899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1100201816357823306886500411463612361171918349738989611497160463291859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1749680149472963734849 : Int) * (450850310930580787997480538109592416471351441469 : Int) * (1100201816357823306886500411463612361171918349738989611497160463291859375 : Int) = (788843839418950768715529577804205704487367351708262142248638059053181 : Int) * 349972802872041212489025 * 3143678043919557194023789797402673858650799899375 := rfl
  have hBridge23 : ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH3) = N3.frac (788843839418950768715529577804205704487367351708262142248638059053181) (1100201816357823306886500411463612361171918349738989611497160463291859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1100201816357823306886500411463612361171918349738989611497160463291859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1100201816357823306886500411463612361171918349738989611497160463291859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1100201816357823306886500411463612361171918349738989611497160463291859375 + (788843839418950768715529577804205704487367351708262142248638059053181 : Int) * 5) * (1100201816357823306886500411463612361171918349738989611497160463291859375 : Int) = (220829207110983612146015611870526677938871037299506184441680730717425056 : Int) * 5 * 1100201816357823306886500411463612361171918349738989611497160463291859375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH3)) = N3.frac (220829207110983612146015611870526677938871037299506184441680730717425056) (1100201816357823306886500411463612361171918349738989611497160463291859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1100201816357823306886500411463612361171918349738989611497160463291859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1100201816357823306886500411463612361171918349738989611497160463291859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (220829207110983612146015611870526677938871037299506184441680730717425056 : Int) * 1100201816357823306886500411463612361171918349738989611497160463291859375 = (220829207110983612146015611870526677938871037299506184441680730717425056 : Int) * 1100201816357823306886500411463612361171918349738989611497160463291859375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH3)) = q11EdgeS002G030082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 2 3 q11EdgeS002G030082P00LogH3 q11EdgeS002G030082P00LogH2 q11EdgeS002G030082P00LogH3_exact hBridge32
theorem q11EdgeS002G030082P00LogH1_exact : hsum (q11EdgeS002G030082P00LogY ^ 2) 1 5 = q11EdgeS002G030082P00LogH1 := by
  have hBridge1 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt2 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge6 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge8 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P00LogH1 = N3.frac (128733284945325336289687919776521110664479221707358184216895543264206506919316097027684689929669) (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P00LogH2 = N3.frac (220829207110983612146015611870526677938871037299506184441680730717425056) (1100201816357823306886500411463612361171918349738989611497160463291859375) := rfl
  have hInt19 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1100201816357823306886500411463612361171918349738989611497160463291859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1749680149472963734849 : Int) * (220829207110983612146015611870526677938871037299506184441680730717425056 : Int) * (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 : Int) = (386380480105941872595152963984561670289105166056645557536070654749003923105362137730012976544 : Int) * 349972802872041212489025 * 1100201816357823306886500411463612361171918349738989611497160463291859375 := rfl
  have hBridge23 : ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH2) = N3.frac (386380480105941872595152963984561670289105166056645557536070654749003923105362137730012976544) (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 + (386380480105941872595152963984561670289105166056645557536070654749003923105362137730012976544 : Int) * 3) * (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 : Int) = (128733284945325336289687919776521110664479221707358184216895543264206506919316097027684689929669 : Int) * 3 * 385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH2)) = N3.frac (128733284945325336289687919776521110664479221707358184216895543264206506919316097027684689929669) (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128733284945325336289687919776521110664479221707358184216895543264206506919316097027684689929669 : Int) * 385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 = (128733284945325336289687919776521110664479221707358184216895543264206506919316097027684689929669 : Int) * 385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH2)) = q11EdgeS002G030082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 1 4 q11EdgeS002G030082P00LogH2 q11EdgeS002G030082P00LogH1 q11EdgeS002G030082P00LogH2_exact hBridge32
theorem q11EdgeS002G030082P00LogH0_exact : hsum (q11EdgeS002G030082P00LogY ^ 2) 0 6 = q11EdgeS002G030082P00LogH0 := by
  have hBridge1 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt2 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge6 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge8 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082P00LogH0 = N3.frac (134979019760174082060368207296875688282441820636636693050502321261638488481121668314113853737328271427385988002880194356) (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082P00LogH1 = N3.frac (128733284945325336289687919776521110664479221707358184216895543264206506919316097027684689929669) (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375) := rfl
  have hInt19 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1749680149472963734849 : Int) * (128733284945325336289687919776521110664479221707358184216895543264206506919316097027684689929669 : Int) * (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 : Int) = (225242073245282466499937882453041218351212407564300238975256083768182667823700493916465707752181474140953749374334981 : Int) * 349972802872041212489025 * 385040713395658183251278300437609646982570349623904615978078417828372508988632204669864030859375 := rfl
  have hBridge23 : ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH1) = N3.frac (225242073245282466499937882453041218351212407564300238975256083768182667823700493916465707752181474140953749374334981) (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 + (225242073245282466499937882453041218351212407564300238975256083768182667823700493916465707752181474140953749374334981 : Int) * 1) * (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 : Int) = (134979019760174082060368207296875688282441820636636693050502321261638488481121668314113853737328271427385988002880194356 : Int) * 1 * 134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH1)) = N3.frac (134979019760174082060368207296875688282441820636636693050502321261638488481121668314113853737328271427385988002880194356) (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134979019760174082060368207296875688282441820636636693050502321261638488481121668314113853737328271427385988002880194356 : Int) * 134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 = (134979019760174082060368207296875688282441820636636693050502321261638488481121668314113853737328271427385988002880194356 : Int) * 134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082P00LogY ^ 2) * q11EdgeS002G030082P00LogH1)) = q11EdgeS002G030082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 0 5 q11EdgeS002G030082P00LogH1 q11EdgeS002G030082P00LogH0 q11EdgeS002G030082P00LogH1_exact hBridge32
theorem q11EdgeS002G030082P00LogP0_exact : (q11EdgeS002G030082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P00LogP0 := by
  have hBridge1 : q11EdgeS002G030082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082P00LogP1_exact : (q11EdgeS002G030082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P00LogP1 := by
  have hBridge1 : q11EdgeS002G030082P00LogP1 = N3.frac (1749680149472963734849) (349972802872041212489025) := rfl
  have hBridge2 : q11EdgeS002G030082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt4 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge8 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge10 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1749680149472963734849 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 1 * 349972802872041212489025 := rfl
  have hBridge15 : (q11EdgeS002G030082P00LogP0 * (q11EdgeS002G030082P00LogY ^ 2)) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1749680149472963734849 : Int) * 349972802872041212489025 = (1749680149472963734849 : Int) * 349972802872041212489025 := rfl
  have hBridge19 : (q11EdgeS002G030082P00LogP0 * (q11EdgeS002G030082P00LogY ^ 2)) = q11EdgeS002G030082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 0 q11EdgeS002G030082P00LogP0 q11EdgeS002G030082P00LogP1 q11EdgeS002G030082P00LogP0_exact hBridge19
theorem q11EdgeS002G030082P00LogP2_exact : (q11EdgeS002G030082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P00LogP2 := by
  have hBridge1 : q11EdgeS002G030082P00LogP2 = N3.frac (3061380625459732717348084319484315177052801) (122480962750112617948978823275428851635745450625) := rfl
  have hBridge2 : q11EdgeS002G030082P00LogP1 = N3.frac (1749680149472963734849) (349972802872041212489025) := rfl
  have hBridge3 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt4 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge8 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge10 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge9.trans hBridge8
  have hInt11 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122480962750112617948978823275428851635745450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1749680149472963734849 : Int) * (1749680149472963734849 : Int) * (122480962750112617948978823275428851635745450625 : Int) = (3061380625459732717348084319484315177052801 : Int) * 349972802872041212489025 * 349972802872041212489025 := rfl
  have hBridge15 : (q11EdgeS002G030082P00LogP1 * (q11EdgeS002G030082P00LogY ^ 2)) = N3.frac (3061380625459732717348084319484315177052801) (122480962750112617948978823275428851635745450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122480962750112617948978823275428851635745450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122480962750112617948978823275428851635745450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3061380625459732717348084319484315177052801 : Int) * 122480962750112617948978823275428851635745450625 = (3061380625459732717348084319484315177052801 : Int) * 122480962750112617948978823275428851635745450625 := rfl
  have hBridge19 : (q11EdgeS002G030082P00LogP1 * (q11EdgeS002G030082P00LogY ^ 2)) = q11EdgeS002G030082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 1 q11EdgeS002G030082P00LogP1 q11EdgeS002G030082P00LogP2 q11EdgeS002G030082P00LogP1_exact hBridge19
theorem q11EdgeS002G030082P00LogP3_exact : (q11EdgeS002G030082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P00LogP3 := by
  have hBridge1 : q11EdgeS002G030082P00LogP3 = N3.frac (5356436910348020348801573860634109796667380482361296461436762049) (42865005832122985982590925121958923162542273366454140707681576491890625) := rfl
  have hBridge2 : q11EdgeS002G030082P00LogP2 = N3.frac (3061380625459732717348084319484315177052801) (122480962750112617948978823275428851635745450625) := rfl
  have hBridge3 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt4 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge8 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge10 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge9.trans hBridge8
  have hInt11 : (122480962750112617948978823275428851635745450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42865005832122985982590925121958923162542273366454140707681576491890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3061380625459732717348084319484315177052801 : Int) * (1749680149472963734849 : Int) * (42865005832122985982590925121958923162542273366454140707681576491890625 : Int) = (5356436910348020348801573860634109796667380482361296461436762049 : Int) * 122480962750112617948978823275428851635745450625 * 349972802872041212489025 := rfl
  have hBridge15 : (q11EdgeS002G030082P00LogP2 * (q11EdgeS002G030082P00LogY ^ 2)) = N3.frac (5356436910348020348801573860634109796667380482361296461436762049) (42865005832122985982590925121958923162542273366454140707681576491890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42865005832122985982590925121958923162542273366454140707681576491890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42865005832122985982590925121958923162542273366454140707681576491890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5356436910348020348801573860634109796667380482361296461436762049 : Int) * 42865005832122985982590925121958923162542273366454140707681576491890625 = (5356436910348020348801573860634109796667380482361296461436762049 : Int) * 42865005832122985982590925121958923162542273366454140707681576491890625 := rfl
  have hBridge19 : (q11EdgeS002G030082P00LogP2 * (q11EdgeS002G030082P00LogY ^ 2)) = q11EdgeS002G030082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 2 q11EdgeS002G030082P00LogP2 q11EdgeS002G030082P00LogP3 q11EdgeS002G030082P00LogP2_exact hBridge19
theorem q11EdgeS002G030082P00LogP4_exact : (q11EdgeS002G030082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P00LogP4 := by
  have hBridge1 : q11EdgeS002G030082P00LogP4 = N3.frac (9372051333940224292347407604471438537850182370693749310786772516978723980324341945601) (15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625) := rfl
  have hBridge2 : q11EdgeS002G030082P00LogP3 = N3.frac (5356436910348020348801573860634109796667380482361296461436762049) (42865005832122985982590925121958923162542273366454140707681576491890625) := rfl
  have hBridge3 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt4 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge8 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge10 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge9.trans hBridge8
  have hInt11 : (42865005832122985982590925121958923162542273366454140707681576491890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5356436910348020348801573860634109796667380482361296461436762049 : Int) * (1749680149472963734849 : Int) * (15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625 : Int) = (9372051333940224292347407604471438537850182370693749310786772516978723980324341945601 : Int) * 42865005832122985982590925121958923162542273366454140707681576491890625 * 349972802872041212489025 := rfl
  have hBridge15 : (q11EdgeS002G030082P00LogP3 * (q11EdgeS002G030082P00LogY ^ 2)) = N3.frac (9372051333940224292347407604471438537850182370693749310786772516978723980324341945601) (15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9372051333940224292347407604471438537850182370693749310786772516978723980324341945601 : Int) * 15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625 = (9372051333940224292347407604471438537850182370693749310786772516978723980324341945601 : Int) * 15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625 := rfl
  have hBridge19 : (q11EdgeS002G030082P00LogP3 * (q11EdgeS002G030082P00LogY ^ 2)) = q11EdgeS002G030082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 3 q11EdgeS002G030082P00LogP3 q11EdgeS002G030082P00LogP4 q11EdgeS002G030082P00LogP3_exact hBridge19
theorem q11EdgeS002G030082P00LogP5_exact : (q11EdgeS002G030082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P00LogP5 := by
  have hBridge1 : q11EdgeS002G030082P00LogP5 = N3.frac (16398092178836820799024752693776707597183804953441986432725140121945070376020573242910587531528640145949249) (5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625) := rfl
  have hBridge2 : q11EdgeS002G030082P00LogP4 = N3.frac (9372051333940224292347407604471438537850182370693749310786772516978723980324341945601) (15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625) := rfl
  have hBridge3 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt4 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge8 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge10 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge9.trans hBridge8
  have hInt11 : (15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9372051333940224292347407604471438537850182370693749310786772516978723980324341945601 : Int) * (1749680149472963734849 : Int) * (5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625 : Int) = (16398092178836820799024752693776707597183804953441986432725140121945070376020573242910587531528640145949249 : Int) * 15001586236194474672127725991075700531788455180152127895249808486819708142414241740384312890625 * 349972802872041212489025 := rfl
  have hBridge15 : (q11EdgeS002G030082P00LogP4 * (q11EdgeS002G030082P00LogY ^ 2)) = N3.frac (16398092178836820799024752693776707597183804953441986432725140121945070376020573242910587531528640145949249) (5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16398092178836820799024752693776707597183804953441986432725140121945070376020573242910587531528640145949249 : Int) * 5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625 = (16398092178836820799024752693776707597183804953441986432725140121945070376020573242910587531528640145949249 : Int) * 5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625 := rfl
  have hBridge19 : (q11EdgeS002G030082P00LogP4 * (q11EdgeS002G030082P00LogY ^ 2)) = q11EdgeS002G030082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 4 q11EdgeS002G030082P00LogP4 q11EdgeS002G030082P00LogP5 q11EdgeS002G030082P00LogP4_exact hBridge19
theorem q11EdgeS002G030082P00LogP6_exact : (q11EdgeS002G030082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P00LogP6 := by
  have hBridge1 : q11EdgeS002G030082P00LogP6 = N3.frac (28691416374538646183624767149563452572217197055731957909583170105681997454463162410188049116871520478608580922396378265446678401) (1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625) := rfl
  have hBridge2 : q11EdgeS002G030082P00LogP5 = N3.frac (16398092178836820799024752693776707597183804953441986432725140121945070376020573242910587531528640145949249) (5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625) := rfl
  have hBridge3 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hInt4 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge8 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge10 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge9.trans hBridge8
  have hInt11 : (5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16398092178836820799024752693776707597183804953441986432725140121945070376020573242910587531528640145949249 : Int) * (1749680149472963734849 : Int) * (1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625 : Int) = (28691416374538646183624767149563452572217197055731957909583170105681997454463162410188049116871520478608580922396378265446678401 : Int) * 5250147182607615568592270236925557677821712008924898421228327214722219707011609135851846286866600907269287048837890625 * 349972802872041212489025 := rfl
  have hBridge15 : (q11EdgeS002G030082P00LogP5 * (q11EdgeS002G030082P00LogY ^ 2)) = N3.frac (28691416374538646183624767149563452572217197055731957909583170105681997454463162410188049116871520478608580922396378265446678401) (1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28691416374538646183624767149563452572217197055731957909583170105681997454463162410188049116871520478608580922396378265446678401 : Int) * 1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625 = (28691416374538646183624767149563452572217197055731957909583170105681997454463162410188049116871520478608580922396378265446678401 : Int) * 1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625 := rfl
  have hBridge19 : (q11EdgeS002G030082P00LogP5 * (q11EdgeS002G030082P00LogY ^ 2)) = q11EdgeS002G030082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00LogY ^ 2) 5 q11EdgeS002G030082P00LogP5 q11EdgeS002G030082P00LogP6 q11EdgeS002G030082P00LogP5_exact hBridge19
def q11EdgeS002G030082P00LogPositive : QI := ⟨((1679992922345 : Rat) / 1099511627776), ((839996461173 : Rat) / 549755813888)⟩
theorem q11EdgeS002G030082P00LogPositive_exact : logPos q11EdgeS002G030082P00LogArgument q11EdgeS002G030082P00LogK = q11EdgeS002G030082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082P00LogArgument q11EdgeS002G030082P00LogK q11EdgeS002G030082P00LogDown q11EdgeS002G030082P00LogUp q11EdgeS002G030082P00LogY q11EdgeS002G030082P00LogH0 q11EdgeS002G030082P00LogP6 q11EdgeS002G030082P00LogPositive
    q11EdgeS002G030082P00LogDown_exact q11EdgeS002G030082P00LogUp_exact q11EdgeS002G030082P00LogY_exact q11EdgeS002G030082P00LogH0_exact q11EdgeS002G030082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P00LogDown = N3.frac (316707085151) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G030082P00LogUp = N3.frac (1266828340605) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082P00LogY = N3.frac (41829178207) (591584992095) := rfl
  have hBridge7 : q11EdgeS002G030082P00LogH0 = N3.frac (134979019760174082060368207296875688282441820636636693050502321261638488481121668314113853737328271427385988002880194356) (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375) := rfl
  have hBridge8 : q11EdgeS002G030082P00LogP6 = N3.frac (28691416374538646183624767149563452572217197055731957909583170105681997454463162410188049116871520478608580922396378265446678401) (1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (316707085151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316707085150 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (591584992095 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591584992094 rfl
  have hInt15 : (0 : Int) * 591584992095 ≤ (41829178207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41829178207 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G030082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41829178207 : Int) * (134979019760174082060368207296875688282441820636636693050502321261638488481121668314113853737328271427385988002880194356 : Int) * (79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625 : Int) = (5646061471754496079845783475058130919492040664519406426724620046920241407486955019160213641266237233595394752347239678987919599692 : Int) * 591584992095 * 134753777686928799593868269414422647064090608229072392811527065177870305813297967820197388029576089953245034253505859375 := rfl
  have hBridge21 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogH0) = N3.frac (5646061471754496079845783475058130919492040664519406426724620046920241407486955019160213641266237233595394752347239678987919599692) (79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5646061471754496079845783475058130919492040664519406426724620046920241407486955019160213641266237233595394752347239678987919599692 : Int) * (79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625 : Int) = (11292122943508992159691566950116261838984081329038812853449240093840482814973910038320427282532474467190789504694479357975839199384 : Int) * 1 * 79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogH0)) = N3.frac (11292122943508992159691566950116261838984081329038812853449240093840482814973910038320427282532474467190789504694479357975839199384) (79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1086983426047273095217603481728305629390896926506726620218916320434819219899231182950079487619313253773084374669898962421719279772997941505161448974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41829178207 : Int) * (28691416374538646183624767149563452572217197055731957909583170105681997454463162410188049116871520478608580922396378265446678401 : Int) * (1086983426047273095217603481728305629390896926506726620218916320434819219899231182950079487619313253773084374669898962421719279772997941505161448974609375 : Int) = (1200138368541814888623360830317969079897465672754247778224977615438567294794459987972539538891287800422768262802298543956750661291646807007 : Int) * 591584992095 * 1837408724987937601946043637198002960590803231956567811617239908498526326022603328615091323007868965829574024954455622922641681206386962890625 := rfl
  have hBridge31 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) = N3.frac (1200138368541814888623360830317969079897465672754247778224977615438567294794459987972539538891287800422768262802298543956750661291646807007) (1086983426047273095217603481728305629390896926506726620218916320434819219899231182950079487619313253773084374669898962421719279772997941505161448974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (591584992095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (41829178207 : Int) * (41829178207 : Int) * (349972802872041212489025 : Int) = (1749680149472963734849 : Int) * 591584992095 * 591584992095 := rfl
  have hBridge36 : (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) = N3.frac (1749680149472963734849) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G030082P00LogY ^ 2) = (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogY) := pow_two q11EdgeS002G030082P00LogY
  have hBridge38 : (q11EdgeS002G030082P00LogY ^ 2) = N3.frac (1749680149472963734849) (349972802872041212489025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 349972802872041212489025 - (1749680149472963734849 : Int) * 1) * (349972802872041212489025 : Int) = (348223122722568248754176 : Int) * 1 * 349972802872041212489025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2)) = N3.frac (348223122722568248754176) (349972802872041212489025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1086983426047273095217603481728305629390896926506726620218916320434819219899231182950079487619313253773084374669898962421719279772997941505161448974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (349972802872041212489025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1081549079984512328792298666707948737333561988559149654504873522518177334325036308738668058525620588893446291870600398983759398525399059975372800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (348223122722568248754176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1200138368541814888623360830317969079897465672754247778224977615438567294794459987972539538891287800422768262802298543956750661291646807007 : Int) * 349972802872041212489025 * (1081549079984512328792298666707948737333561988559149654504873522518177334325036308738668058525620588893446291870600398983759398525399059975372800000000000 : Int) = (1200138368541814888623360830317969079897465672754247778224977615438567294794459987972539538891287800422768262802298543956750661291646807007 : Int) * 1086983426047273095217603481728305629390896926506726620218916320434819219899231182950079487619313253773084374669898962421719279772997941505161448974609375 * (348223122722568248754176 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) / ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2))) = N3.frac (1200138368541814888623360830317969079897465672754247778224977615438567294794459987972539538891287800422768262802298543956750661291646807007) (1081549079984512328792298666707948737333561988559149654504873522518177334325036308738668058525620588893446291870600398983759398525399059975372800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1081549079984512328792298666707948737333561988559149654504873522518177334325036308738668058525620588893446291870600398983759398525399059975372800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (540774539992256164396149333353974368666780994279574827252436761259088667162518154369334029262810294446723145935300199491879699262699529987686400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1200138368541814888623360830317969079897465672754247778224977615438567294794459987972539538891287800422768262802298543956750661291646807007 : Int) * (540774539992256164396149333353974368666780994279574827252436761259088667162518154369334029262810294446723145935300199491879699262699529987686400000000000 : Int) = (1200138368541814888623360830317969079897465672754247778224977615438567294794459987972539538891287800422768262802298543956750661291646807007 : Int) * 1 * 1081549079984512328792298666707948737333561988559149654504873522518177334325036308738668058525620588893446291870600398983759398525399059975372800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) / ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2)))) = N3.frac (1200138368541814888623360830317969079897465672754247778224977615438567294794459987972539538891287800422768262802298543956750661291646807007) (540774539992256164396149333353974368666780994279574827252436761259088667162518154369334029262810294446723145935300199491879699262699529987686400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G030082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G030082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G030082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G030082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1266828340605 : Int) * 274877906944 - (316707085151 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G030082P00LogUp - q11EdgeS002G030082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1266828340604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (316707085151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1266828340604 : Int) = (1 : Int) * 1099511627776 * (316707085151 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G030082P00LogUp - q11EdgeS002G030082P00LogDown) / q11EdgeS002G030082P00LogDown) = N3.frac (1) (1266828340604) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (540774539992256164396149333353974368666780994279574827252436761259088667162518154369334029262810294446723145935300199491879699262699529987686400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (41639639579403724658503498668256026387342136559527261698437630616949827371513897886438720253236392672397682237018115360874736843227863809051852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11292122943508992159691566950116261838984081329038812853449240093840482814973910038320427282532474467190789504694479357975839199384 : Int) * 540774539992256164396149333353974368666780994279574827252436761259088667162518154369334029262810294446723145935300199491879699262699529987686400000000000 - (1200138368541814888623360830317969079897465672754247778224977615438567294794459987972539538891287800422768262802298543956750661291646807007 : Int) * 79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625) * (41639639579403724658503498668256026387342136559527261698437630616949827371513897886438720253236392672397682237018115360874736843227863809051852800000000000 : Int) = (5898267470333698166739817606092694575848449543642856353382049775816946361600867217607988527973928974298056774934675911010055598567176696835189638095801837 : Int) * 79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625 * 540774539992256164396149333353974368666780994279574827252436761259088667162518154369334029262810294446723145935300199491879699262699529987686400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) / ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2))))) = N3.frac (5898267470333698166739817606092694575848449543642856353382049775816946361600867217607988527973928974298056774934675911010055598567176696835189638095801837) (41639639579403724658503498668256026387342136559527261698437630616949827371513897886438720253236392672397682237018115360874736843227863809051852800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G030082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (41639639579403724658503498668256026387342136559527261698437630616949827371513897886438720253236392672397682237018115360874736843227863809051852800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5898267470333698166739817606092694575848449543642856353382049775816946361600867217607988527973928974298056774934675911010055598567176696835189638095801837 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 41639639579403724658503498668256026387342136559527261698437630616949827371513897886438720253236392672397682237018115360874736843227863809051852800000000000) * (406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000 : Int) = (621318994319586870707219731823237924185345362391950412190457799744283168869852108435625758087193896128947307796546248482241939698990027002844161772235953906115973 : Int) * 41639639579403724658503498668256026387342136559527261698437630616949827371513897886438720253236392672397682237018115360874736843227863809051852800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) / ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2))))) + ((q11EdgeS002G030082P00LogK : Rat) * L2.lo)) = N3.frac (621318994319586870707219731823237924185345362391950412190457799744283168869852108435625758087193896128947307796546248482241939698990027002844161772235953906115973) (406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (540774539992256164396149333353974368666780994279574827252436761259088667162518154369334029262810294446723145935300199491879699262699529987686400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11292122943508992159691566950116261838984081329038812853449240093840482814973910038320427282532474467190789504694479357975839199384 : Int) * 540774539992256164396149333353974368666780994279574827252436761259088667162518154369334029262810294446723145935300199491879699262699529987686400000000000 + (1200138368541814888623360830317969079897465672754247778224977615438567294794459987972539538891287800422768262802298543956750661291646807007 : Int) * 79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625) * (8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000 : Int) = (1179653494066776597609714609117108514683263702176232112619130785994958601630728951394277374962415349077409206651188203464505430508589207287405710340816183 : Int) * 79718312507693161292566399372002551942399017427559533450589973678128954633495110838791036178816418801191472508458268044395556640625 * 540774539992256164396149333353974368666780994279574827252436761259088667162518154369334029262810294446723145935300199491879699262699529987686400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) / ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2))))) = N3.frac (1179653494066776597609714609117108514683263702176232112619130785994958601630728951394277374962415349077409206651188203464505430508589207287405710340816183) (8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1266828340604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1179653494066776597609714609117108514683263702176232112619130785994958601630728951394277374962415349077409206651188203464505430508589207287405710340816183 : Int) * 1266828340604 + (1 : Int) * 8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000) * (8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000 : Int) = (1179653494073350438475881326739273489528919239429758097687301709104013999432707793454210734973202599545875817724576175949457328325513638491102350340816183 : Int) * 8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000 * 1266828340604 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) / ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2))))) + ((q11EdgeS002G030082P00LogUp - q11EdgeS002G030082P00LogDown) / q11EdgeS002G030082P00LogDown)) = N3.frac (1179653494073350438475881326739273489528919239429758097687301709104013999432707793454210734973202599545875817724576175949457328325513638491102350340816183) (8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G030082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1179653494073350438475881326739273489528919239429758097687301709104013999432707793454210734973202599545875817724576175949457328325513638491102350340816183 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000) * (406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000 : Int) = (621318994319909663927169617631465271071216003513458675743476774771843502453441434713916429978161784988363321021103648424449228835068422767903454616911098492230267 : Int) * 8327927915880744931700699733651205277468427311905452339687526123389965474302779577287744050647278534479536447403623072174947368645572761810370560000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) / ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2))))) + ((q11EdgeS002G030082P00LogUp - q11EdgeS002G030082P00LogDown) / q11EdgeS002G030082P00LogDown)) + ((q11EdgeS002G030082P00LogK : Rat) * L2.hi)) = N3.frac (621318994319909663927169617631465271071216003513458675743476774771843502453441434713916429978161784988363321021103648424449228835068422767903454616911098492230267) (406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1679992922345 : Int) * 406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000 ≤ (621318994319586870707219731823237924185345362391950412190457799744283168869852108435625758087193896128947307796546248482241939698990027002844161772235953906115973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25182950654412209986847863726575745529951716322542130620799959518010583166079365278914589595647719838846618518549228592755333354124506021586642465678955064066048 rfl
  have hInt114 : (621318994319586870707219731823237924185345362391950412190457799744283168869852108435625758087193896128947307796546248482241939698990027002844161772235953906115973 : Int) * 1099511627776 < ((1679992922345 : Int)+1) * 406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381454154613202288631350365455612012158936336016591284403005026975640074758861043768338537877363927352536997077330804228287018630522601488685357534321044935933951 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) / ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2))))) + ((q11EdgeS002G030082P00LogK : Rat) * L2.lo))) = N3.frac (1679992922345) 1099511627776 := root129_rdn_cert (1679992922345 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1679992922346 : Int)-1) * 406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000 < (621318994319909663927169617631465271071216003513458675743476774771843502453441434713916429978161784988363321021103648424449228835068422767903454616911098492230267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380097849356567552136219411288008860008224779737648642188756800059870080108627986993746061558404445132296046121134033014593030141212446825824400272360157785096191 rfl
  have hInt118 : (621318994319909663927169617631465271071216003513458675743476774771843502453441434713916429978161784988363321021103648424449228835068422767903454616911098492230267 : Int) * 1099511627776 ≤ (1679992922346 : Int) * 406637105267614498618198229182187757688888052339133415023804986493650657924940409047253127473011647191383615595880032821042351984647107510272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26539255911046946481978817894178897680663272601484772835048186433780577816312422053507065914607202059087569474745999806449321843434660684447599727639842214903808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) / ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2))))) + ((q11EdgeS002G030082P00LogUp - q11EdgeS002G030082P00LogDown) / q11EdgeS002G030082P00LogDown)) + ((q11EdgeS002G030082P00LogK : Rat) * L2.hi))) = N3.frac (1679992922346) 1099511627776 := root129_rup_cert (1679992922346 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G030082P00LogPositive.lo = N3.frac (1679992922345) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G030082P00LogPositive.hi = N3.frac (839996461173) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1679992922345 : Int) * 1099511627776 = (1679992922345 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) / ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2))))) + ((q11EdgeS002G030082P00LogK : Rat) * L2.lo))) = q11EdgeS002G030082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1679992922346 : Int) * 549755813888 = (839996461173 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082P00LogY * q11EdgeS002G030082P00LogP6) / ((1 : Rat) - (q11EdgeS002G030082P00LogY ^ 2))))) + ((q11EdgeS002G030082P00LogUp - q11EdgeS002G030082P00LogDown) / q11EdgeS002G030082P00LogDown)) + ((q11EdgeS002G030082P00LogK : Rat) * L2.hi))) = q11EdgeS002G030082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G030082P00LogValue : QI := ⟨((1679992922345 : Rat) / 1099511627776), ((839996461173 : Rat) / 549755813888)⟩
theorem q11EdgeS002G030082P00LogValue_exact : logI q11EdgeS002G030082P00LogArgument = q11EdgeS002G030082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082P00LogArgument q11EdgeS002G030082P00LogK q11EdgeS002G030082P00LogPositive q11EdgeS002G030082P00LogValue q11EdgeS002G030082P00LogK_exact q11EdgeS002G030082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P00LogArgument = N3.frac (456588023618038524766415813850447075940561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (456588023618038524766415813850447075940561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456588023618038524766415813850447075940560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P00LogPositive.lo = N3.frac (1679992922345) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G030082P00LogPositive.hi = N3.frac (839996461173) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G030082P00LogValue.lo = N3.frac (1679992922345) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G030082P00LogValue.hi = N3.frac (839996461173) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1679992922345 : Int) * 1099511627776 = (1679992922345 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G030082P00LogPositive.lo = q11EdgeS002G030082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (839996461173 : Int) * 549755813888 = (839996461173 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G030082P00LogPositive.hi = q11EdgeS002G030082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082P00AtanMagnitude : Rat := ((672972359767858875831 : Rat) / 60796600287500000000)
def q11EdgeS002G030082P00AtanReduced : Rat := ((60796600287500000000 : Rat) / 672972359767858875831)
def q11EdgeS002G030082P00AtanRatio : Rat := ((60796600287500000000 : Rat) / 672972359767858875831)
def q11EdgeS002G030082P00AtanDown : Rat := ((99330333519 : Rat) / 1099511627776)
def q11EdgeS002G030082P00AtanUp : Rat := ((6208145845 : Rat) / 68719476736)
def q11EdgeS002G030082P00AtanIndex : Nat := 0
theorem q11EdgeS002G030082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082P00AtanArgument = q11EdgeS002G030082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082P00AtanArgument = N3.frac (672972359767858875831) (60796600287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (0 : Int) * 60796600287500000000 ≤ (672972359767858875831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672972359767858875831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082P00AtanMagnitude = N3.frac (672972359767858875831) (60796600287500000000) := rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (672972359767858875831 : Int) * 60796600287500000000 = (672972359767858875831 : Int) * 60796600287500000000 := rfl
  have hBridge11 : q11EdgeS002G030082P00AtanArgument = q11EdgeS002G030082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082P00AtanMagnitude = q11EdgeS002G030082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G030082P00AtanMagnitude = N3.frac (672972359767858875831) (60796600287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (1 : Int) * 60796600287500000000 < (672972359767858875831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612175759480358875830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (672972359767858875831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (672972359767858875831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60796600287500000000 * (672972359767858875831 : Int) = (60796600287500000000 : Int) * 1 * (672972359767858875831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082P00AtanMagnitude) = N3.frac (60796600287500000000) (672972359767858875831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082P00AtanReduced = N3.frac (60796600287500000000) (672972359767858875831) := rfl
  have hInt14 : (672972359767858875831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (672972359767858875831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60796600287500000000 : Int) * 672972359767858875831 = (60796600287500000000 : Int) * 672972359767858875831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082P00AtanMagnitude) = q11EdgeS002G030082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082P00AtanIndex_exact : atIdx q11EdgeS002G030082P00AtanReduced = q11EdgeS002G030082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G030082P00AtanReduced = N3.frac (60796600287500000000) (672972359767858875831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (672972359767858875831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672972359767858875830 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60796600287500000000 : Int) * 8 < (1 : Int) * 672972359767858875831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186599557467858875830 rfl
  have hBridge13 : q11EdgeS002G030082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G030082P00AtanIndex]
theorem q11EdgeS002G030082P00AtanRatio_exact : (q11EdgeS002G030082P00AtanReduced - (q11EdgeS002G030082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082P00AtanReduced * ((q11EdgeS002G030082P00AtanIndex : Rat) / 4)) = q11EdgeS002G030082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G030082P00AtanReduced = N3.frac (60796600287500000000) (672972359767858875831) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G030082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G030082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (672972359767858875831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (672972359767858875831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60796600287500000000 : Int) * 1 - (0 : Int) * 672972359767858875831) * (672972359767858875831 : Int) = (60796600287500000000 : Int) * 672972359767858875831 * 1 := rfl
  have hBridge16 : (q11EdgeS002G030082P00AtanReduced - ((q11EdgeS002G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (60796600287500000000) (672972359767858875831) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (672972359767858875831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60796600287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 672972359767858875831 * 1 := rfl
  have hBridge22 : (q11EdgeS002G030082P00AtanReduced * ((q11EdgeS002G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082P00AtanReduced * ((q11EdgeS002G030082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (672972359767858875831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (672972359767858875831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60796600287500000000 : Int) * 1 * (672972359767858875831 : Int) = (60796600287500000000 : Int) * 672972359767858875831 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P00AtanReduced - ((q11EdgeS002G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P00AtanReduced * ((q11EdgeS002G030082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60796600287500000000) (672972359767858875831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082P00AtanRatio = N3.frac (60796600287500000000) (672972359767858875831) := rfl
  have hInt35 : (672972359767858875831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (672972359767858875831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60796600287500000000 : Int) * 672972359767858875831 = (60796600287500000000 : Int) * 672972359767858875831 := rfl
  have hBridge38 : ((q11EdgeS002G030082P00AtanReduced - ((q11EdgeS002G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082P00AtanReduced * ((q11EdgeS002G030082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082P00AtanDown_exact : rdn q11EdgeS002G030082P00AtanRatio = q11EdgeS002G030082P00AtanDown := by
  have hBridge1 : q11EdgeS002G030082P00AtanRatio = N3.frac (60796600287500000000) (672972359767858875831) := rfl
  have hInt2 : 0 < (672972359767858875831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99330333519 : Int) * 672972359767858875831 ≤ (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546075032782361720711 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 < ((99330333519 : Int)+1) * 672972359767858875831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126897326985497155119 rfl
  have hBridge5 : (rdn q11EdgeS002G030082P00AtanRatio) = N3.frac (99330333519) 1099511627776 := root129_rdn_cert (99330333519 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99330333519 : Int) * 1099511627776 = (99330333519 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082P00AtanRatio) = q11EdgeS002G030082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082P00AtanUp_exact : rup q11EdgeS002G030082P00AtanRatio = q11EdgeS002G030082P00AtanUp := by
  have hBridge1 : q11EdgeS002G030082P00AtanRatio = N3.frac (60796600287500000000) (672972359767858875831) := rfl
  have hInt2 : 0 < (672972359767858875831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99330333520 : Int)-1) * 672972359767858875831 < (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546075032782361720710 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 ≤ (99330333520 : Int) * 672972359767858875831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126897326985497155120 rfl
  have hBridge5 : (rup q11EdgeS002G030082P00AtanRatio) = N3.frac (99330333520) 1099511627776 := root129_rup_cert (99330333520 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082P00AtanUp = N3.frac (6208145845) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99330333520 : Int) * 68719476736 = (6208145845 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082P00AtanRatio) = q11EdgeS002G030082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082P00AtanH0 : Rat := ((991474777565850698139215237523666667483241957923655364783754419933773912804804188459782143006280462851455637081471440644157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G030082P00AtanH1 : Rat := ((818351400099185418230436221998721981174235494555332392758521290103339068545051663745025323455380969 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G030082P00AtanH2 : Rat := ((135259128701459036407978325860671840277367322498454550777107083588830986877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G030082P00AtanH3 : Rat := ((15975149765371093750522126223289021619383312719175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G030082P00AtanH4 : Rat := ((13209385379347958947457687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G030082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082P00AtanP1 : Rat := ((9866515156995774923361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G030082P00AtanP2 : Rat := ((97348121343227361083603657616626605423536321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G030082P00AtanP3 : Rat := ((960486714738016654155149624830904946081048552197956542989374894881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G030082P00AtanP4 : Rat := ((9476656729055718472359701351826323347573510619901127302993473132005346604223425206215041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G030082P00AtanP5 : Rat := ((93501577254874249004100123475140881199030403584193845259316271467545371277509395058415950255301094072660472801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G030082P00AtanP6 : Rat := ((922534729188228178598176800474699124613657977432887802209522268606010321219048791358904687073321928994818755467375205624789800004161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G030082P00AtanH6_exact : hsum (-q11EdgeS002G030082P00AtanDown ^ 2) 6 0 = q11EdgeS002G030082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge8 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (-9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082P00AtanH5_exact : hsum (-q11EdgeS002G030082P00AtanDown ^ 2) 5 1 = q11EdgeS002G030082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge8 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (-9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9866515156995774923361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH6)) = q11EdgeS002G030082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P00AtanDown ^ 2) 5 0 q11EdgeS002G030082P00AtanH6 q11EdgeS002G030082P00AtanH5 q11EdgeS002G030082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d62c8f5e31de7840 : q11EdgeS002G030082P00AtanH4 = N3.frac (13209385379347958947457687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanH4_exact : hsum (-q11EdgeS002G030082P00AtanDown ^ 2) 4 2 = q11EdgeS002G030082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge8 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (-9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P00AtanH4 = N3.frac (13209385379347958947457687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d62c8f5e31de7840
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9866515156995774923361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9866515156995774923361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH5) = N3.frac (-9866515156995774923361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9866515156995774923361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13209385379347958947457687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH5)) = N3.frac (13209385379347958947457687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13209385379347958947457687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13209385379347958947457687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH5)) = q11EdgeS002G030082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P00AtanDown ^ 2) 4 1 q11EdgeS002G030082P00AtanH5 q11EdgeS002G030082P00AtanH4 q11EdgeS002G030082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b4946f6828376fa : q11EdgeS002G030082P00AtanH3 = N3.frac (15975149765371093750522126223289021619383312719175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanH3_exact : hsum (-q11EdgeS002G030082P00AtanDown ^ 2) 3 3 = q11EdgeS002G030082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge8 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (-9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P00AtanH3 = N3.frac (15975149765371093750522126223289021619383312719175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b4946f6828376fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P00AtanH4 = N3.frac (13209385379347958947457687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d62c8f5e31de7840
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9866515156995774923361 : Int) * (13209385379347958947457687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14481177895548335674058133798584513833135036223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH4) = N3.frac (-14481177895548335674058133798584513833135036223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14481177895548335674058133798584513833135036223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15975149765371093750522126223289021619383312719175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH4)) = N3.frac (15975149765371093750522126223289021619383312719175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15975149765371093750522126223289021619383312719175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15975149765371093750522126223289021619383312719175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH4)) = q11EdgeS002G030082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P00AtanDown ^ 2) 3 2 q11EdgeS002G030082P00AtanH4 q11EdgeS002G030082P00AtanH3 q11EdgeS002G030082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4e218d0a452365b3 : q11EdgeS002G030082P00AtanH2 = N3.frac (135259128701459036407978325860671840277367322498454550777107083588830986877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanH2_exact : hsum (-q11EdgeS002G030082P00AtanDown ^ 2) 2 4 = q11EdgeS002G030082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge8 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (-9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P00AtanH2 = N3.frac (135259128701459036407978325860671840277367322498454550777107083588830986877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e218d0a452365b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P00AtanH3 = N3.frac (15975149765371093750522126223289021619383312719175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b4946f6828376fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9866515156995774923361 : Int) * (15975149765371093750522126223289021619383312719175 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-157619057295311393987116339306577088269787512193621799651318782140147175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH3) = N3.frac (-157619057295311393987116339306577088269787512193621799651318782140147175) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-157619057295311393987116339306577088269787512193621799651318782140147175 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135259128701459036407978325860671840277367322498454550777107083588830986877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH3)) = N3.frac (135259128701459036407978325860671840277367322498454550777107083588830986877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135259128701459036407978325860671840277367322498454550777107083588830986877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135259128701459036407978325860671840277367322498454550777107083588830986877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH3)) = q11EdgeS002G030082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P00AtanDown ^ 2) 2 3 q11EdgeS002G030082P00AtanH3 q11EdgeS002G030082P00AtanH2 q11EdgeS002G030082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_777b6c2ba0facaf8 : q11EdgeS002G030082P00AtanH1 = N3.frac (818351400099185418230436221998721981174235494555332392758521290103339068545051663745025323455380969) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanH1_exact : hsum (-q11EdgeS002G030082P00AtanDown ^ 2) 1 5 = q11EdgeS002G030082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge8 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (-9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P00AtanH1 = N3.frac (818351400099185418230436221998721981174235494555332392758521290103339068545051663745025323455380969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_777b6c2ba0facaf8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P00AtanH2 = N3.frac (135259128701459036407978325860671840277367322498454550777107083588830986877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e218d0a452365b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9866515156995774923361 : Int) * (135259128701459036407978325860671840277367322498454550777107083588830986877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1334536243454987830549044958851860982601915517326307890363242969405175293498316004605026671733597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH2) = N3.frac (-1334536243454987830549044958851860982601915517326307890363242969405175293498316004605026671733597) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1334536243454987830549044958851860982601915517326307890363242969405175293498316004605026671733597 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818351400099185418230436221998721981174235494555332392758521290103339068545051663745025323455380969 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH2)) = N3.frac (818351400099185418230436221998721981174235494555332392758521290103339068545051663745025323455380969) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818351400099185418230436221998721981174235494555332392758521290103339068545051663745025323455380969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818351400099185418230436221998721981174235494555332392758521290103339068545051663745025323455380969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH2)) = q11EdgeS002G030082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P00AtanDown ^ 2) 1 4 q11EdgeS002G030082P00AtanH2 q11EdgeS002G030082P00AtanH1 q11EdgeS002G030082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c7a304c1500a3562 : q11EdgeS002G030082P00AtanH0 = N3.frac (991474777565850698139215237523666667483241957923655364783754419933773912804804188459782143006280462851455637081471440644157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanH0_exact : hsum (-q11EdgeS002G030082P00AtanDown ^ 2) 0 6 = q11EdgeS002G030082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge8 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (-9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082P00AtanH0 = N3.frac (991474777565850698139215237523666667483241957923655364783754419933773912804804188459782143006280462851455637081471440644157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7a304c1500a3562
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082P00AtanH1 = N3.frac (818351400099185418230436221998721981174235494555332392758521290103339068545051663745025323455380969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_777b6c2ba0facaf8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9866515156995774923361 : Int) * (818351400099185418230436221998721981174235494555332392758521290103339068545051663745025323455380969 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2691425497609108878313643697492904133694772315595687656049432334375421671679671472631318006572602251367084128036344305603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH1) = N3.frac (-2691425497609108878313643697492904133694772315595687656049432334375421671679671472631318006572602251367084128036344305603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2691425497609108878313643697492904133694772315595687656049432334375421671679671472631318006572602251367084128036344305603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991474777565850698139215237523666667483241957923655364783754419933773912804804188459782143006280462851455637081471440644157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH1)) = N3.frac (991474777565850698139215237523666667483241957923655364783754419933773912804804188459782143006280462851455637081471440644157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991474777565850698139215237523666667483241957923655364783754419933773912804804188459782143006280462851455637081471440644157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991474777565850698139215237523666667483241957923655364783754419933773912804804188459782143006280462851455637081471440644157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082P00AtanDown ^ 2)) * q11EdgeS002G030082P00AtanH1)) = q11EdgeS002G030082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082P00AtanDown ^ 2) 0 5 q11EdgeS002G030082P00AtanH1 q11EdgeS002G030082P00AtanH0 q11EdgeS002G030082P00AtanH1_exact hBridge33
theorem q11EdgeS002G030082P00AtanP0_exact : (q11EdgeS002G030082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G030082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9612bd42b07df75f : q11EdgeS002G030082P00AtanP1 = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanP1_exact : (q11EdgeS002G030082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G030082P00AtanP1 = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9612bd42b07df75f
  have hBridge2 : q11EdgeS002G030082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge10 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9866515156995774923361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P00AtanP0 * (q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9866515156995774923361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9866515156995774923361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P00AtanP0 * (q11EdgeS002G030082P00AtanDown ^ 2)) = q11EdgeS002G030082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00AtanDown ^ 2) 0 q11EdgeS002G030082P00AtanP0 q11EdgeS002G030082P00AtanP1 q11EdgeS002G030082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6c8981a4c10c0ef8 : q11EdgeS002G030082P00AtanP2 = N3.frac (97348121343227361083603657616626605423536321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanP2_exact : (q11EdgeS002G030082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G030082P00AtanP2 = N3.frac (97348121343227361083603657616626605423536321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c8981a4c10c0ef8
  have hBridge2 : q11EdgeS002G030082P00AtanP1 = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9612bd42b07df75f
  have hBridge3 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge10 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9866515156995774923361 : Int) * (9866515156995774923361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (97348121343227361083603657616626605423536321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P00AtanP1 * (q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (97348121343227361083603657616626605423536321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97348121343227361083603657616626605423536321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (97348121343227361083603657616626605423536321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P00AtanP1 * (q11EdgeS002G030082P00AtanDown ^ 2)) = q11EdgeS002G030082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00AtanDown ^ 2) 1 q11EdgeS002G030082P00AtanP1 q11EdgeS002G030082P00AtanP2 q11EdgeS002G030082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_12a15d25d6d64932 : q11EdgeS002G030082P00AtanP3 = N3.frac (960486714738016654155149624830904946081048552197956542989374894881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanP3_exact : (q11EdgeS002G030082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G030082P00AtanP3 = N3.frac (960486714738016654155149624830904946081048552197956542989374894881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_12a15d25d6d64932
  have hBridge2 : q11EdgeS002G030082P00AtanP2 = N3.frac (97348121343227361083603657616626605423536321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c8981a4c10c0ef8
  have hBridge3 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge10 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97348121343227361083603657616626605423536321 : Int) * (9866515156995774923361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (960486714738016654155149624830904946081048552197956542989374894881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P00AtanP2 * (q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (960486714738016654155149624830904946081048552197956542989374894881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (960486714738016654155149624830904946081048552197956542989374894881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (960486714738016654155149624830904946081048552197956542989374894881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P00AtanP2 * (q11EdgeS002G030082P00AtanDown ^ 2)) = q11EdgeS002G030082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00AtanDown ^ 2) 2 q11EdgeS002G030082P00AtanP2 q11EdgeS002G030082P00AtanP3 q11EdgeS002G030082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e71226be88bf207 : q11EdgeS002G030082P00AtanP4 = N3.frac (9476656729055718472359701351826323347573510619901127302993473132005346604223425206215041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanP4_exact : (q11EdgeS002G030082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G030082P00AtanP4 = N3.frac (9476656729055718472359701351826323347573510619901127302993473132005346604223425206215041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e71226be88bf207
  have hBridge2 : q11EdgeS002G030082P00AtanP3 = N3.frac (960486714738016654155149624830904946081048552197956542989374894881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_12a15d25d6d64932
  have hBridge3 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge10 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (960486714738016654155149624830904946081048552197956542989374894881 : Int) * (9866515156995774923361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9476656729055718472359701351826323347573510619901127302993473132005346604223425206215041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P00AtanP3 * (q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (9476656729055718472359701351826323347573510619901127302993473132005346604223425206215041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9476656729055718472359701351826323347573510619901127302993473132005346604223425206215041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9476656729055718472359701351826323347573510619901127302993473132005346604223425206215041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P00AtanP3 * (q11EdgeS002G030082P00AtanDown ^ 2)) = q11EdgeS002G030082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00AtanDown ^ 2) 3 q11EdgeS002G030082P00AtanP3 q11EdgeS002G030082P00AtanP4 q11EdgeS002G030082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cfa8b8704febb8fc : q11EdgeS002G030082P00AtanP5 = N3.frac (93501577254874249004100123475140881199030403584193845259316271467545371277509395058415950255301094072660472801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanP5_exact : (q11EdgeS002G030082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G030082P00AtanP5 = N3.frac (93501577254874249004100123475140881199030403584193845259316271467545371277509395058415950255301094072660472801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cfa8b8704febb8fc
  have hBridge2 : q11EdgeS002G030082P00AtanP4 = N3.frac (9476656729055718472359701351826323347573510619901127302993473132005346604223425206215041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e71226be88bf207
  have hBridge3 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge10 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9476656729055718472359701351826323347573510619901127302993473132005346604223425206215041 : Int) * (9866515156995774923361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (93501577254874249004100123475140881199030403584193845259316271467545371277509395058415950255301094072660472801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P00AtanP4 * (q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (93501577254874249004100123475140881199030403584193845259316271467545371277509395058415950255301094072660472801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93501577254874249004100123475140881199030403584193845259316271467545371277509395058415950255301094072660472801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (93501577254874249004100123475140881199030403584193845259316271467545371277509395058415950255301094072660472801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P00AtanP4 * (q11EdgeS002G030082P00AtanDown ^ 2)) = q11EdgeS002G030082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00AtanDown ^ 2) 4 q11EdgeS002G030082P00AtanP4 q11EdgeS002G030082P00AtanP5 q11EdgeS002G030082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_761fe7fafa940455 : q11EdgeS002G030082P00AtanP6 = N3.frac (922534729188228178598176800474699124613657977432887802209522268606010321219048791358904687073321928994818755467375205624789800004161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanP6_exact : (q11EdgeS002G030082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G030082P00AtanP6 = N3.frac (922534729188228178598176800474699124613657977432887802209522268606010321219048791358904687073321928994818755467375205624789800004161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_761fe7fafa940455
  have hBridge2 : q11EdgeS002G030082P00AtanP5 = N3.frac (93501577254874249004100123475140881199030403584193845259316271467545371277509395058415950255301094072660472801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cfa8b8704febb8fc
  have hBridge3 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99330333519 : Int) * (99330333519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9866515156995774923361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082P00AtanDown ^ 2) = (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanDown) := pow_two q11EdgeS002G030082P00AtanDown
  have hBridge10 : (q11EdgeS002G030082P00AtanDown ^ 2) = N3.frac (9866515156995774923361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93501577254874249004100123475140881199030403584193845259316271467545371277509395058415950255301094072660472801 : Int) * (9866515156995774923361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (922534729188228178598176800474699124613657977432887802209522268606010321219048791358904687073321928994818755467375205624789800004161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082P00AtanP5 * (q11EdgeS002G030082P00AtanDown ^ 2)) = N3.frac (922534729188228178598176800474699124613657977432887802209522268606010321219048791358904687073321928994818755467375205624789800004161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (922534729188228178598176800474699124613657977432887802209522268606010321219048791358904687073321928994818755467375205624789800004161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (922534729188228178598176800474699124613657977432887802209522268606010321219048791358904687073321928994818755467375205624789800004161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082P00AtanP5 * (q11EdgeS002G030082P00AtanDown ^ 2)) = q11EdgeS002G030082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082P00AtanDown ^ 2) 5 q11EdgeS002G030082P00AtanP5 q11EdgeS002G030082P00AtanP6 q11EdgeS002G030082P00AtanP5_exact hBridge19
def q11EdgeS002G030082P00AtanSeries : QI := ⟨((1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889 : Rat) / (5005 * 2 ^ 520)), ((1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G030082P00AtanShifted : QI := ⟨((1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889 : Rat) / (5005 * 2 ^ 520)), ((1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G030082P00AtanPositive : QI := ⟨((485175797504597017532758838192591299564314024749748781588146723029166203894044503542455224406728831153040702233915080277593860350789033938752043377880072375571351436891656173 : Rat) / (95462799072265625 * 2 ^ 520)), ((485175797504896374204199417219161866655481908066715521936325417995828313825171252482299953109828531051966872571091334626017566005400225725855372318462102132251169257039982611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G030082P00AtanValue : QI := ⟨((1628047401611 : Rat) / 1099511627776), ((1628047401613 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1f31b94197fe9449 : q11EdgeS002G030082P00AtanSeries.lo = N3.frac (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd3ca01f90b866f9 : q11EdgeS002G030082P00AtanSeries.hi = N3.frac (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanSeries_exact : atser q11EdgeS002G030082P00AtanRatio = q11EdgeS002G030082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082P00AtanRatio q11EdgeS002G030082P00AtanDown q11EdgeS002G030082P00AtanUp q11EdgeS002G030082P00AtanH0 q11EdgeS002G030082P00AtanP6 q11EdgeS002G030082P00AtanSeries
    q11EdgeS002G030082P00AtanDown_exact q11EdgeS002G030082P00AtanUp_exact q11EdgeS002G030082P00AtanH0_exact q11EdgeS002G030082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P00AtanDown = N3.frac (99330333519) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082P00AtanUp = N3.frac (6208145845) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G030082P00AtanH0 = N3.frac (991474777565850698139215237523666667483241957923655364783754419933773912804804188459782143006280462851455637081471440644157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7a304c1500a3562
  have hBridge7 : q11EdgeS002G030082P00AtanP6 = N3.frac (922534729188228178598176800474699124613657977432887802209522268606010321219048791358904687073321928994818755467375205624789800004161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_761fe7fafa940455
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (99330333519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99330333519 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G030082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (99330333519 : Int) * (991474777565850698139215237523666667483241957923655364783754419933773912804804188459782143006280462851455637081471440644157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (98483520331292288831127242236152613736893696023931252123583933845012144651242824785198291182894391686688778185935181974457527008598483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanH0) = N3.frac (98483520331292288831127242236152613736893696023931252123583933845012144651242824785198291182894391686688778185935181974457527008598483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (99330333519 : Int) * (922534729188228178598176800474699124613657977432887802209522268606010321219048791358904687073321928994818755467375205624789800004161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (91635682333127049108830799476480181569051988921003720832778752058292508414644439101613847797525395214311783403530883898221575608682619717772559 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanP6) = N3.frac (91635682333127049108830799476480181569051988921003720832778752058292508414644439101613847797525395214311783403530883898221575608682619717772559) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (91635682333127049108830799476480181569051988921003720832778752058292508414644439101613847797525395214311783403530883898221575608682619717772559 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (91635682333127049108830799476480181569051988921003720832778752058292508414644439101613847797525395214311783403530883898221575608682619717772559 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanP6) / (13 : Rat)) = N3.frac (91635682333127049108830799476480181569051988921003720832778752058292508414644439101613847797525395214311783403530883898221575608682619717772559) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((98483520331292288831127242236152613736893696023931252123583933845012144651242824785198291182894391686688778185935181974457527008598483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (91635682333127049108830799476480181569051988921003720832778752058292508414644439101613847797525395214311783403530883898221575608682619717772559 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanH0) - ((q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanP6) / (13 : Rat))) = N3.frac (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((98483520331292288831127242236152613736893696023931252123583933845012144651242824785198291182894391686688778185935181974457527008598483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (91635682333127049108830799476480181569051988921003720832778752058292508414644439101613847797525395214311783403530883898221575608682619717772559 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1547770516955575123287868051864191104126530219952859148793711841452918854326303124993554592823967857944842008400107890156602718548409115506570080066563438738319 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanH0) + ((q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanP6) / (13 : Rat))) = N3.frac (1547770516955575123287868051864191104126530219952859148793711841452918854326303124993554592823967857944842008400107890156602718548409115506570080066563438738319) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6208145845 : Int) * 1099511627776 - (99330333519 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G030082P00AtanUp - q11EdgeS002G030082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1547770516955575123287868051864191104126530219952859148793711841452918854326303124993554592823967857944842008400107890156602718548409115506570080066563438738319 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanH0) + ((q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P00AtanUp - q11EdgeS002G030082P00AtanDown)) = N3.frac (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G030082P00AtanSeries.lo = N3.frac (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f31b94197fe9449
  have hBridge52 : q11EdgeS002G030082P00AtanSeries.hi = N3.frac (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd3ca01f90b866f9
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanH0) - ((q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanP6) / (13 : Rat))) = q11EdgeS002G030082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanH0) + ((q11EdgeS002G030082P00AtanDown * q11EdgeS002G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G030082P00AtanUp - q11EdgeS002G030082P00AtanDown)) = q11EdgeS002G030082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_93e2ae25a2d17482 : q11EdgeS002G030082P00AtanShifted.lo = N3.frac (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5390588b0ae445be : q11EdgeS002G030082P00AtanShifted.hi = N3.frac (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanShifted_exact : atanS q11EdgeS002G030082P00AtanReduced = q11EdgeS002G030082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082P00AtanReduced q11EdgeS002G030082P00AtanRatio q11EdgeS002G030082P00AtanIndex q11EdgeS002G030082P00AtanSeries q11EdgeS002G030082P00AtanShifted
    q11EdgeS002G030082P00AtanIndex_exact q11EdgeS002G030082P00AtanRatio_exact q11EdgeS002G030082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P00AtanSeries.lo = N3.frac (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f31b94197fe9449
  have hBridge5 : q11EdgeS002G030082P00AtanSeries.hi = N3.frac (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd3ca01f90b866f9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G030082P00AtanSeries.lo) = N3.frac (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G030082P00AtanSeries.hi) = N3.frac (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G030082P00AtanShifted.lo = N3.frac (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93e2ae25a2d17482
  have hBridge17 : q11EdgeS002G030082P00AtanShifted.hi = N3.frac (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5390588b0ae445be
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G030082P00AtanSeries.lo) = q11EdgeS002G030082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G030082P00AtanSeries.hi) = q11EdgeS002G030082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G030082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c03efdb3608bfb46 : q11EdgeS002G030082P00AtanPositive.lo = N3.frac (485175797504597017532758838192591299564314024749748781588146723029166203894044503542455224406728831153040702233915080277593860350789033938752043377880072375571351436891656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_970d42f3a8908d6c : q11EdgeS002G030082P00AtanPositive.hi = N3.frac (485175797504896374204199417219161866655481908066715521936325417995828313825171252482299953109828531051966872571091334626017566005400225725855372318462102132251169257039982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082P00AtanPositive_exact : atanP q11EdgeS002G030082P00AtanMagnitude = q11EdgeS002G030082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082P00AtanMagnitude q11EdgeS002G030082P00AtanReduced q11EdgeS002G030082P00AtanShifted q11EdgeS002G030082P00AtanPositive
    q11EdgeS002G030082P00AtanReduced_exact q11EdgeS002G030082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P00AtanMagnitude = N3.frac (672972359767858875831) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (1 : Int) * 60796600287500000000 < (672972359767858875831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612175759480358875830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082P00AtanShifted.lo = N3.frac (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93e2ae25a2d17482
  have hBridge24 : q11EdgeS002G030082P00AtanShifted.hi = N3.frac (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5390588b0ae445be
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1547770516971199474782199592982255998261645017313130882497750022062968934909228110546347519752669989990674785715762823946865358696000832624844917934521421069199 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (485175797504597017532758838192591299564314024749748781588146723029166203894044503542455224406728831153040702233915080277593860350789033938752043377880072375571351436891656173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P00AtanShifted.hi) = N3.frac (485175797504597017532758838192591299564314024749748781588146723029166203894044503542455224406728831153040702233915080277593860350789033938752043377880072375571351436891656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1547770516955504563812471544036377304410933330213050978762242668587877614687218239762075316605859615282037913845792870083381999767807484893351394449380753867889 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (485175797504896374204199417219161866655481908066715521936325417995828313825171252482299953109828531051966872571091334626017566005400225725855372318462102132251169257039982611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P00AtanShifted.lo) = N3.frac (485175797504896374204199417219161866655481908066715521936325417995828313825171252482299953109828531051966872571091334626017566005400225725855372318462102132251169257039982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082P00AtanPositive.lo = N3.frac (485175797504597017532758838192591299564314024749748781588146723029166203894044503542455224406728831153040702233915080277593860350789033938752043377880072375571351436891656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c03efdb3608bfb46
  have hBridge46 : q11EdgeS002G030082P00AtanPositive.hi = N3.frac (485175797504896374204199417219161866655481908066715521936325417995828313825171252482299953109828531051966872571091334626017566005400225725855372318462102132251169257039982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_970d42f3a8908d6c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (485175797504597017532758838192591299564314024749748781588146723029166203894044503542455224406728831153040702233915080277593860350789033938752043377880072375571351436891656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (485175797504597017532758838192591299564314024749748781588146723029166203894044503542455224406728831153040702233915080277593860350789033938752043377880072375571351436891656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082P00AtanShifted.hi) = q11EdgeS002G030082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (485175797504896374204199417219161866655481908066715521936325417995828313825171252482299953109828531051966872571091334626017566005400225725855372318462102132251169257039982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (485175797504896374204199417219161866655481908066715521936325417995828313825171252482299953109828531051966872571091334626017566005400225725855372318462102132251169257039982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082P00AtanShifted.lo) = q11EdgeS002G030082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082P00AtanValue_exact : atanI q11EdgeS002G030082P00AtanArgument = q11EdgeS002G030082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082P00AtanArgument q11EdgeS002G030082P00AtanMagnitude q11EdgeS002G030082P00AtanPositive q11EdgeS002G030082P00AtanValue
    q11EdgeS002G030082P00AtanMagnitude_exact q11EdgeS002G030082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P00AtanArgument = N3.frac (672972359767858875831) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (0 : Int) * 60796600287500000000 ≤ (672972359767858875831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672972359767858875831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082P00AtanPositive.lo = N3.frac (485175797504597017532758838192591299564314024749748781588146723029166203894044503542455224406728831153040702233915080277593860350789033938752043377880072375571351436891656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c03efdb3608bfb46
  have hBridge10 : q11EdgeS002G030082P00AtanPositive.hi = N3.frac (485175797504896374204199417219161866655481908066715521936325417995828313825171252482299953109828531051966872571091334626017566005400225725855372318462102132251169257039982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_970d42f3a8908d6c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1628047401611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (485175797504597017532758838192591299564314024749748781588146723029166203894044503542455224406728831153040702233915080277593860350789033938752043377880072375571351436891656173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117557956596201562943871642717320496810798193063659028912267641295288498677973999925557951493661982240843032375871759373556487065286916907005200651785762808901416527748661248 rfl
  have hInt13 : (485175797504597017532758838192591299564314024749748781588146723029166203894044503542455224406728831153040702233915080277593860350789033938752043377880072375571351436891656173 : Int) * 1099511627776 < ((1628047401611 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 210108443254202238244448645935122178326087675745251756515009824651134494342133923018257384748161023889960724705297003734466160314956210937632984959910774791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G030082P00AtanPositive.lo) = N3.frac (1628047401611) 1099511627776 := root129_rdn_cert (1628047401611 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1628047401613 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (485175797504896374204199417219161866655481908066715521936325417995828313825171252482299953109828531051966872571091334626017566005400225725855372318462102132251169257039982611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 119037697847034018120121131406294600404447163333442143203024719104692482281426038020003067937255197984549461344649860312980961910347436430084137661184925887319828135344603135 rfl
  have hInt17 : (485175797504896374204199417219161866655481908066715521936325417995828313825171252482299953109828531051966872571091334626017566005400225725855372318462102132251169257039982611 : Int) * 1099511627776 ≤ (1628047401613 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 208628702003369783068199157246148074732438705475468642224252746841730510738681884923812268304567808146254295736518902795041685469895691414554047950511611712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G030082P00AtanPositive.hi) = N3.frac (1628047401613) 1099511627776 := root129_rup_cert (1628047401613 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082P00AtanValue.lo = N3.frac (1628047401611) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G030082P00AtanValue.hi = N3.frac (1628047401613) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628047401611 : Int) * 1099511627776 = (1628047401611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082P00AtanPositive.lo) = q11EdgeS002G030082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628047401613 : Int) * 1099511627776 = (1628047401613 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082P00AtanPositive.hi) = q11EdgeS002G030082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082P00 : EV := ⟨⟨((-120199318945 : Rat) / 549755813888), ((-240398637887 : Rat) / 1099511627776)⟩, ⟨((1679992922345 : Rat) / 2199023255552), ((839996461173 : Rat) / 1099511627776)⟩, ⟨((1628047401611 : Rat) / 1099511627776), ((1628047401613 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G030082P00AtU_exact : edge q11EdgeS002G030082P00U q11EdgeS002G030082Y = q11EdgeS002G030082P00 := by
  refine q11Edge082_exact q11EdgeS002G030082P00U q11EdgeS002G030082Y q11EdgeS002G030082P00LogArgument q11EdgeS002G030082P00AtanArgument q11EdgeS002G030082P00LogValue q11EdgeS002G030082P00AtanValue q11EdgeS002G030082P00
    q11EdgeS002G030082P00LogArgument_exact q11EdgeS002G030082P00AtanArgument_exact q11EdgeS002G030082P00LogValue_exact q11EdgeS002G030082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082P00U = N3.frac (672972359767858875831) (314755472843930845000) := rfl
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
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (672972359767858875831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672972359767858875831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082P00LogValue.lo = N3.frac (1679992922345) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G030082P00LogValue.hi = N3.frac (839996461173) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1679992922345 : Int) * (2199023255552 : Int) = (1679992922345 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.lo) = N3.frac (1679992922345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (839996461173 : Int) * (1099511627776 : Int) = (839996461173 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.hi) = N3.frac (839996461173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082P00AtanValue.lo = N3.frac (1628047401611) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G030082P00AtanValue.hi = N3.frac (1628047401613) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1679992922345 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-519030333207 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.lo) - (1 : Rat)) = N3.frac (-519030333207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (672972359767858875831 : Int) * (-519030333207 : Int) * (692154604596069934776650301440000 : Int) = (-349293068129412873491516369020017 : Int) * 314755472843930845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.lo) - (1 : Rat))) = N3.frac (-349293068129412873491516369020017) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (1628047401611 : Int) * (2162983139362718546177032192 : Int) = (618623419530293441019765625 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082P00AtanValue.lo) = N3.frac (618623419530293441019765625) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-349293068129412873491516369020017 : Int) * 2162983139362718546177032192 + (618623419530293441019765625 : Int) * 692154604596069934776650301440000) * (692154604596069934776650301440000 : Int) = (-151333573879718972365191369020017 : Int) * 692154604596069934776650301440000 * 2162983139362718546177032192 := rfl
  have hBridge57 : ((q11EdgeS002G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P00AtanValue.lo)) = N3.frac (-151333573879718972365191369020017) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((839996461173 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-259515166603 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.hi) - (1 : Rat)) = N3.frac (-259515166603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (672972359767858875831 : Int) * (-259515166603 : Int) * (346077302298034967388325150720000 : Int) = (-174646534064369950565874255072093 : Int) * 314755472843930845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.hi) - (1 : Rat))) = N3.frac (-174646534064369950565874255072093) (346077302298034967388325150720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (1628047401613 : Int) * (2162983139362718546177032192 : Int) = (618623419531053398523359375 : Int) * 62951094568786169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082P00AtanValue.hi) = N3.frac (618623419531053398523359375) (2162983139362718546177032192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2162983139362718546177032192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346077302298034967388325150720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-174646534064369950565874255072093 : Int) * 2162983139362718546177032192 + (618623419531053398523359375 : Int) * 346077302298034967388325150720000) * (346077302298034967388325150720000 : Int) = (-75666786939401406802136755072093 : Int) * 346077302298034967388325150720000 * 2162983139362718546177032192 := rfl
  have hBridge77 : ((q11EdgeS002G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P00AtanValue.hi)) = N3.frac (-75666786939401406802136755072093) (346077302298034967388325150720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692154604596069934776650301440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-240398637890 : Int) * 692154604596069934776650301440000 ≤ (-151333573879718972365191369020017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 537383028806350970089115964407808 rfl
  have hInt80 : (-151333573879718972365191369020017 : Int) * 1099511627776 < ((-240398637890 : Int)+1) * 692154604596069934776650301440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154771575789718964687534337032191 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P00AtanValue.lo))) = N3.frac (-240398637890) 1099511627776 := root129_rdn_cert (-240398637890 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346077302298034967388325150720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-240398637887 : Int)-1) * 346077302298034967388325150720000 < (-75666786939401406802136755072093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80200515066124662464703818104831 rfl
  have hInt84 : (-75666786939401406802136755072093 : Int) * 1099511627776 ≤ (-240398637887 : Int) * 346077302298034967388325150720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 265876787231910304923621332615168 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P00AtanValue.hi))) = N3.frac (-240398637887) 1099511627776 := root129_rup_cert (-240398637887 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082P00.g.lo = N3.frac (-120199318945) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-240398637890 : Int) * 549755813888 = (-120199318945 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P00AtanValue.lo))) = q11EdgeS002G030082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082P00.g.hi = N3.frac (-240398637887) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-240398637887 : Int) * 1099511627776 = (-240398637887 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082P00AtanValue.hi))) = q11EdgeS002G030082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082P00.l.lo = N3.frac (1679992922345) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1679992922345 : Int) * 2199023255552 = (1679992922345 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.lo) = q11EdgeS002G030082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082P00.l.hi = N3.frac (839996461173) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (839996461173 : Int) * 1099511627776 = (839996461173 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082P00LogValue.hi) = q11EdgeS002G030082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082P00.a.lo = N3.frac (1628047401611) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1628047401611 : Int) * 1099511627776 = (1628047401611 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G030082P00AtanValue.lo = q11EdgeS002G030082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082P00.a.hi = N3.frac (1628047401613) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1628047401613 : Int) * 1099511627776 = (1628047401613 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G030082P00AtanValue.hi = q11EdgeS002G030082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082P00_exact : edge (q11EdgeS002G030082X - pinnedEdge 0) q11EdgeS002G030082Y = q11EdgeS002G030082P00 := by
  rw [q11EdgeS002G030082P00U_exact]
  exact q11EdgeS002G030082P00AtU_exact

end Li2Lean.P0.Q11Data
end
