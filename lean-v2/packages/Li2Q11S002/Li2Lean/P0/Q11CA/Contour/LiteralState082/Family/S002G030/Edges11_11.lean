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
def q11EdgeS002G030082F02U : Rat := ((1538549910088668699581 : Rat) / 314755472843930845000)
def q11EdgeS002G030082F02LogArgument : Rat := ((2370832052440368584610847563705385629575561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082F02AtanArgument : Rat := ((1538549910088668699581 : Rat) / 60796600287500000000)
theorem q11EdgeS002G030082F02U_exact : q11EdgeS002G030082X + frequencyEdge 2 = q11EdgeS002G030082F02U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 2 + (5 : Int) * 314755472843930845000) * (314755472843930845000 : Int) = (1538549910088668699581 : Int) * 314755472843930845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G030082X + frequencyEdge 2) = N3.frac (1538549910088668699581) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082F02U = N3.frac (1538549910088668699581) (314755472843930845000) := rfl
  have hInt9 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1538549910088668699581 : Int) * 314755472843930845000 = (1538549910088668699581 : Int) * 314755472843930845000 := rfl
  have hBridge12 : (q11EdgeS002G030082X + frequencyEdge 2) = q11EdgeS002G030082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082F02LogArgument_exact : q11EdgeS002G030082F02U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082F02LogArgument := by
  have hBridge1 : q11EdgeS002G030082F02U = N3.frac (1538549910088668699581) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1538549910088668699581 : Int) * (1538549910088668699581 : Int) * (99071007685206487618886951142414025000000 : Int) = (2367135825833850539528191313705385629575561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082F02U * q11EdgeS002G030082F02U) = N3.frac (2367135825833850539528191313705385629575561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02U ^ 2) = (q11EdgeS002G030082F02U * q11EdgeS002G030082F02U) := pow_two q11EdgeS002G030082F02U
  have hBridge8 : (q11EdgeS002G030082F02U ^ 2) = N3.frac (2367135825833850539528191313705385629575561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2367135825833850539528191313705385629575561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (2370832052440368584610847563705385629575561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082F02U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (2370832052440368584610847563705385629575561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082F02LogArgument = N3.frac (2370832052440368584610847563705385629575561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2370832052440368584610847563705385629575561 : Int) * 99071007685206487618886951142414025000000 = (2370832052440368584610847563705385629575561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082F02U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082F02AtanArgument_exact : q11EdgeS002G030082F02U / q11EdgeS002G030082Y = q11EdgeS002G030082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G030082F02U = N3.frac (1538549910088668699581) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1538549910088668699581 : Int) * 62951094568786169 * (60796600287500000000 : Int) = (1538549910088668699581 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082F02U / q11EdgeS002G030082Y) = N3.frac (1538549910088668699581) (60796600287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082F02AtanArgument = N3.frac (1538549910088668699581) (60796600287500000000) := rfl
  have hInt10 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1538549910088668699581 : Int) * 60796600287500000000 = (1538549910088668699581 : Int) * 60796600287500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082F02U / q11EdgeS002G030082Y) = q11EdgeS002G030082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082F02LogK : Int := 5
def q11EdgeS002G030082F02LogDown : Rat := ((411125166381 : Rat) / 549755813888)
def q11EdgeS002G030082F02LogUp : Rat := ((822250332763 : Rat) / 1099511627776)
def q11EdgeS002G030082F02LogY : Rat := ((-138630647507 : Rat) / 960880980269)
theorem q11EdgeS002G030082F02LogK_exact : logRed q11EdgeS002G030082F02LogArgument = q11EdgeS002G030082F02LogK := by
  have hBridge1 : q11EdgeS002G030082F02LogArgument = N3.frac (2370832052440368584610847563705385629575561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30034563638849327451933757118235777517959 : Int) * 2370832052440368584610847563705385629575561 + (718746158132363444103144035962049067311569 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082F02LogArgument.num = (2370832052440368584610847563705385629575561 : Int) ∧ q11EdgeS002G030082F02LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (-30034563638849327451933757118235777517959) (718746158132363444103144035962049067311569) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2370832052440368584610847563705385629575561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2370832052440368584610847563705385629575561 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2370832052440368584610847563705385629575561 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2370832052440368584610847563705385629575561 : Int) * 1 * (1585136122963303801902191218278624400000000 : Int) = (2370832052440368584610847563705385629575561 : Int) * 99071007685206487618886951142414025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082F02LogArgument / pow2z (4 : Int)) = N3.frac (2370832052440368584610847563705385629575561) (1585136122963303801902191218278624400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1585136122963303801902191218278624400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1585136122963303801902191218278624399999999 rfl
  have hInt41 : (4 : Int) * 1585136122963303801902191218278624400000000 < (2370832052440368584610847563705385629575561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771951665467890546223777818001659288726682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G030082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G030082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2370832052440368584610847563705385629575561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G030082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G030082F02LogDown_exact : rdn (q11EdgeS002G030082F02LogArgument / pow2z q11EdgeS002G030082F02LogK) = q11EdgeS002G030082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G030082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F02LogArgument = N3.frac (2370832052440368584610847563705385629575561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3170272245926607603804382436557248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2370832052440368584610847563705385629575561 : Int) * 1 * (3170272245926607603804382436557248800000000 : Int) = (2370832052440368584610847563705385629575561 : Int) * 99071007685206487618886951142414025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F02LogArgument / pow2z q11EdgeS002G030082F02LogK) = N3.frac (2370832052440368584610847563705385629575561) (3170272245926607603804382436557248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3170272245926607603804382436557248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822250332762 : Int) * 3170272245926607603804382436557248800000000 ≤ (2370832052440368584610847563705385629575561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2938454380933272663606232209198457498382336 rfl
  have hInt18 : (2370832052440368584610847563705385629575561 : Int) * 1099511627776 < ((822250332762 : Int)+1) * 3170272245926607603804382436557248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231817864993334940198150227358791301617663 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082F02LogArgument / pow2z q11EdgeS002G030082F02LogK)) = N3.frac (822250332762) 1099511627776 := root129_rdn_cert (822250332762 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082F02LogDown = N3.frac (411125166381) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822250332762 : Int) * 549755813888 = (411125166381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082F02LogArgument / pow2z q11EdgeS002G030082F02LogK)) = q11EdgeS002G030082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082F02LogUp_exact : rup (q11EdgeS002G030082F02LogArgument / pow2z q11EdgeS002G030082F02LogK) = q11EdgeS002G030082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G030082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G030082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F02LogArgument = N3.frac (2370832052440368584610847563705385629575561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3170272245926607603804382436557248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2370832052440368584610847563705385629575561 : Int) * 1 * (3170272245926607603804382436557248800000000 : Int) = (2370832052440368584610847563705385629575561 : Int) * 99071007685206487618886951142414025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F02LogArgument / pow2z q11EdgeS002G030082F02LogK) = N3.frac (2370832052440368584610847563705385629575561) (3170272245926607603804382436557248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3170272245926607603804382436557248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822250332763 : Int)-1) * 3170272245926607603804382436557248800000000 < (2370832052440368584610847563705385629575561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2938454380933272663606232209198457498382335 rfl
  have hInt18 : (2370832052440368584610847563705385629575561 : Int) * 1099511627776 ≤ (822250332763 : Int) * 3170272245926607603804382436557248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231817864993334940198150227358791301617664 rfl
  have hBridge19 : (rup (q11EdgeS002G030082F02LogArgument / pow2z q11EdgeS002G030082F02LogK)) = N3.frac (822250332763) 1099511627776 := root129_rup_cert (822250332763 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082F02LogUp = N3.frac (822250332763) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822250332763 : Int) * 1099511627776 = (822250332763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082F02LogArgument / pow2z q11EdgeS002G030082F02LogK)) = q11EdgeS002G030082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082F02LogY_exact : logCoordinate q11EdgeS002G030082F02LogDown = q11EdgeS002G030082F02LogY := by
  have hBridge1 : q11EdgeS002G030082F02LogDown = N3.frac (411125166381) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((411125166381 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-138630647507 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082F02LogDown - (1 : Rat)) = N3.frac (-138630647507) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((411125166381 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (960880980269 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082F02LogDown + (1 : Rat)) = N3.frac (960880980269) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-138630647507 : Int) * 549755813888 * (960880980269 : Int) = (-138630647507 : Int) * 549755813888 * (960880980269 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082F02LogDown - (1 : Rat)) / (q11EdgeS002G030082F02LogDown + (1 : Rat))) = N3.frac (-138630647507) (960880980269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082F02LogDown = ((q11EdgeS002G030082F02LogDown - (1 : Rat)) / (q11EdgeS002G030082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082F02LogDown = N3.frac (-138630647507) (960880980269) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt23 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-138630647507 : Int) * 960880980269 = (-138630647507 : Int) * 960880980269 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082F02LogDown = q11EdgeS002G030082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082F02LogH0 : Rat := ((30405301590030338643478517498710739290078979875391591622828931992393645375625572793994922945620635525602291674296982220284 : Rat) / 30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045)
def q11EdgeS002G030082F02LogH1 : Rat := ((11038735735395134190097397610858048594319905220577969170027899949181743657700281239622170156111311 : Rat) / 32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845)
def q11EdgeS002G030082F02LogH2 : Rat := ((7190753129309017896373629936143941149493425266377632622271083784197889504 : Rat) / 35418494401026270779272670083435455830045520449395013785871187135022584645)
def q11EdgeS002G030082F02LogH3 : Rat := ((1114077496324029794866465690567384645599813462235 : Rat) / 7672217347178380408937873598919041244906890548889)
def q11EdgeS002G030082F02LogH4 : Rat := ((939016449865795346206492 : Rat) / 8309630324184429305811249)
def q11EdgeS002G030082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082F02LogP1 : Rat := ((19218456428210085315049 : Rat) / 923292258242714367312361)
def q11EdgeS002G030082F02LogP2 : Rat := ((369349067483009550130907854209543237585872401 : Rat) / 852468594130931156548652622102115693878543394321)
def q11EdgeS002G030082F02LogP3 : Rat := ((7098318960222245484703956715003010629070141098916859089555599062649 : Rat) / 787077653356139350650503779631899018445456009986555861908248603000501881)
def q11EdgeS002G030082F02LogP4 : Rat := ((136418733650568742619179313148195622120573643458337390677924861883444276092250544253504801 : Rat) / 726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041)
def q11EdgeS002G030082F02LogP5 : Rat := ((2621757488655052330083009579028747149977159634468347643417462948191200274943252395455343998484250100640519050249 : Rat) / 670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801)
def q11EdgeS002G030082F02LogP6 : Rat := ((50386132061050620275746364929721670268997562838661058565136441178402818311517549009116062454716818483146665319371922451938447426897201 : Rat) / 619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161)
theorem q11EdgeS002G030082F02LogH6_exact : hsum (q11EdgeS002G030082F02LogY ^ 2) 6 0 = q11EdgeS002G030082F02LogH6 := by
  have hBridge1 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt2 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge6 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge8 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082F02LogH5_exact : hsum (q11EdgeS002G030082F02LogY ^ 2) 5 1 = q11EdgeS002G030082F02LogH5 := by
  have hBridge1 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt2 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge6 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge8 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19218456428210085315049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 923292258242714367312361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH6)) = q11EdgeS002G030082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 5 0 q11EdgeS002G030082F02LogH6 q11EdgeS002G030082F02LogH5 q11EdgeS002G030082F02LogH6_exact hBridge32
theorem q11EdgeS002G030082F02LogH4_exact : hsum (q11EdgeS002G030082F02LogY ^ 2) 4 2 = q11EdgeS002G030082F02LogH4 := by
  have hBridge1 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt2 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge6 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge8 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F02LogH4 = N3.frac (939016449865795346206492) (8309630324184429305811249) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19218456428210085315049 : Int) * (1 : Int) * (923292258242714367312361 : Int) = (1747132402564553210459 : Int) * 923292258242714367312361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH5) = N3.frac (1747132402564553210459) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8309630324184429305811249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 923292258242714367312361 + (1747132402564553210459 : Int) * 9) * (8309630324184429305811249 : Int) = (939016449865795346206492 : Int) * 9 * 923292258242714367312361 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH5)) = N3.frac (939016449865795346206492) (8309630324184429305811249) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8309630324184429305811249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8309630324184429305811249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (939016449865795346206492 : Int) * 8309630324184429305811249 = (939016449865795346206492 : Int) * 8309630324184429305811249 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH5)) = q11EdgeS002G030082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 4 1 q11EdgeS002G030082F02LogH5 q11EdgeS002G030082F02LogH4 q11EdgeS002G030082F02LogH5_exact hBridge32
theorem q11EdgeS002G030082F02LogH3_exact : hsum (q11EdgeS002G030082F02LogY ^ 2) 3 3 = q11EdgeS002G030082F02LogH3 := by
  have hBridge1 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt2 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge6 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge8 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F02LogH3 = N3.frac (1114077496324029794866465690567384645599813462235) (7672217347178380408937873598919041244906890548889) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F02LogH4 = N3.frac (939016449865795346206492) (8309630324184429305811249) := rfl
  have hInt19 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8309630324184429305811249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7672217347178380408937873598919041244906890548889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19218456428210085315049 : Int) * (939016449865795346206492 : Int) * (7672217347178380408937873598919041244906890548889 : Int) = (18046446727118307875340890721807324898829098108 : Int) * 923292258242714367312361 * 8309630324184429305811249 := rfl
  have hBridge23 : ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH4) = N3.frac (18046446727118307875340890721807324898829098108) (7672217347178380408937873598919041244906890548889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7672217347178380408937873598919041244906890548889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7672217347178380408937873598919041244906890548889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7672217347178380408937873598919041244906890548889 + (18046446727118307875340890721807324898829098108 : Int) * 7) * (7672217347178380408937873598919041244906890548889 : Int) = (1114077496324029794866465690567384645599813462235 : Int) * 7 * 7672217347178380408937873598919041244906890548889 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH4)) = N3.frac (1114077496324029794866465690567384645599813462235) (7672217347178380408937873598919041244906890548889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7672217347178380408937873598919041244906890548889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7672217347178380408937873598919041244906890548889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1114077496324029794866465690567384645599813462235 : Int) * 7672217347178380408937873598919041244906890548889 = (1114077496324029794866465690567384645599813462235 : Int) * 7672217347178380408937873598919041244906890548889 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH4)) = q11EdgeS002G030082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 3 2 q11EdgeS002G030082F02LogH4 q11EdgeS002G030082F02LogH3 q11EdgeS002G030082F02LogH4_exact hBridge32
theorem q11EdgeS002G030082F02LogH2_exact : hsum (q11EdgeS002G030082F02LogY ^ 2) 2 4 = q11EdgeS002G030082F02LogH2 := by
  have hBridge1 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt2 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge6 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge8 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F02LogH2 = N3.frac (7190753129309017896373629936143941149493425266377632622271083784197889504) (35418494401026270779272670083435455830045520449395013785871187135022584645) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F02LogH3 = N3.frac (1114077496324029794866465690567384645599813462235) (7672217347178380408937873598919041244906890548889) := rfl
  have hInt19 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7672217347178380408937873598919041244906890548889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7083698880205254155854534016687091166009104089879002757174237427004516929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19218456428210085315049 : Int) * (1114077496324029794866465690567384645599813462235 : Int) * (7083698880205254155854534016687091166009104089879002757174237427004516929 : Int) = (21410849820752748103819183891369996696864235299725973019369271438674515 : Int) * 923292258242714367312361 * 7672217347178380408937873598919041244906890548889 := rfl
  have hBridge23 : ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH3) = N3.frac (21410849820752748103819183891369996696864235299725973019369271438674515) (7083698880205254155854534016687091166009104089879002757174237427004516929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7083698880205254155854534016687091166009104089879002757174237427004516929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35418494401026270779272670083435455830045520449395013785871187135022584645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7083698880205254155854534016687091166009104089879002757174237427004516929 + (21410849820752748103819183891369996696864235299725973019369271438674515 : Int) * 5) * (35418494401026270779272670083435455830045520449395013785871187135022584645 : Int) = (7190753129309017896373629936143941149493425266377632622271083784197889504 : Int) * 5 * 7083698880205254155854534016687091166009104089879002757174237427004516929 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH3)) = N3.frac (7190753129309017896373629936143941149493425266377632622271083784197889504) (35418494401026270779272670083435455830045520449395013785871187135022584645) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35418494401026270779272670083435455830045520449395013785871187135022584645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35418494401026270779272670083435455830045520449395013785871187135022584645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7190753129309017896373629936143941149493425266377632622271083784197889504 : Int) * 35418494401026270779272670083435455830045520449395013785871187135022584645 = (7190753129309017896373629936143941149493425266377632622271083784197889504 : Int) * 35418494401026270779272670083435455830045520449395013785871187135022584645 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH3)) = q11EdgeS002G030082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 2 3 q11EdgeS002G030082F02LogH3 q11EdgeS002G030082F02LogH2 q11EdgeS002G030082F02LogH3_exact hBridge32
theorem q11EdgeS002G030082F02LogH1_exact : hsum (q11EdgeS002G030082F02LogY ^ 2) 1 5 = q11EdgeS002G030082F02LogH1 := by
  have hBridge1 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt2 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge6 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge8 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F02LogH1 = N3.frac (11038735735395134190097397610858048594319905220577969170027899949181743657700281239622170156111311) (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F02LogH2 = N3.frac (7190753129309017896373629936143941149493425266377632622271083784197889504) (35418494401026270779272670083435455830045520449395013785871187135022584645) := rfl
  have hInt19 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35418494401026270779272670083435455830045520449395013785871187135022584645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19218456428210085315049 : Int) * (7190753129309017896373629936143941149493425266377632622271083784197889504 : Int) * (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 : Int) = (138195175701640681825539293796415188597486165382956667398749287807401095012868420456208730345696 : Int) * 923292258242714367312361 * 35418494401026270779272670083435455830045520449395013785871187135022584645 := rfl
  have hBridge23 : ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH2) = N3.frac (138195175701640681825539293796415188597486165382956667398749287807401095012868420456208730345696) (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 + (138195175701640681825539293796415188597486165382956667398749287807401095012868420456208730345696 : Int) * 3) * (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 : Int) = (11038735735395134190097397610858048594319905220577969170027899949181743657700281239622170156111311 : Int) * 3 * 32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH2)) = N3.frac (11038735735395134190097397610858048594319905220577969170027899949181743657700281239622170156111311) (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11038735735395134190097397610858048594319905220577969170027899949181743657700281239622170156111311 : Int) * 32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 = (11038735735395134190097397610858048594319905220577969170027899949181743657700281239622170156111311 : Int) * 32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH2)) = q11EdgeS002G030082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 1 4 q11EdgeS002G030082F02LogH2 q11EdgeS002G030082F02LogH1 q11EdgeS002G030082F02LogH2_exact hBridge32
theorem q11EdgeS002G030082F02LogH0_exact : hsum (q11EdgeS002G030082F02LogY ^ 2) 0 6 = q11EdgeS002G030082F02LogH0 := by
  have hBridge1 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt2 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge6 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge8 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F02LogH0 = N3.frac (30405301590030338643478517498710739290078979875391591622828931992393645375625572793994922945620635525602291674296982220284) (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F02LogH1 = N3.frac (11038735735395134190097397610858048594319905220577969170027899949181743657700281239622170156111311) (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845) := rfl
  have hInt19 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19218456428210085315049 : Int) * (11038735735395134190097397610858048594319905220577969170027899949181743657700281239622170156111311 : Int) * (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 : Int) = (212147461753217000070313046527294949836115879816922478351065461208646675147521899393111625527069116250428838284147419239 : Int) * 923292258242714367312361 * 32701621679080480524815574951184900217167257165585037507887451984123027688062238457497884277296845 := rfl
  have hBridge23 : ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH1) = N3.frac (212147461753217000070313046527294949836115879816922478351065461208646675147521899393111625527069116250428838284147419239) (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 + (212147461753217000070313046527294949836115879816922478351065461208646675147521899393111625527069116250428838284147419239 : Int) * 1) * (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 : Int) = (30405301590030338643478517498710739290078979875391591622828931992393645375625572793994922945620635525602291674296982220284 : Int) * 1 * 30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH1)) = N3.frac (30405301590030338643478517498710739290078979875391591622828931992393645375625572793994922945620635525602291674296982220284) (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30405301590030338643478517498710739290078979875391591622828931992393645375625572793994922945620635525602291674296982220284 : Int) * 30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 = (30405301590030338643478517498710739290078979875391591622828931992393645375625572793994922945620635525602291674296982220284 : Int) * 30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082F02LogY ^ 2) * q11EdgeS002G030082F02LogH1)) = q11EdgeS002G030082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 0 5 q11EdgeS002G030082F02LogH1 q11EdgeS002G030082F02LogH0 q11EdgeS002G030082F02LogH1_exact hBridge32
theorem q11EdgeS002G030082F02LogP0_exact : (q11EdgeS002G030082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082F02LogP0 := by
  have hBridge1 : q11EdgeS002G030082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082F02LogP1_exact : (q11EdgeS002G030082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082F02LogP1 := by
  have hBridge1 : q11EdgeS002G030082F02LogP1 = N3.frac (19218456428210085315049) (923292258242714367312361) := rfl
  have hBridge2 : q11EdgeS002G030082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt4 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge8 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge10 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19218456428210085315049 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 1 * 923292258242714367312361 := rfl
  have hBridge15 : (q11EdgeS002G030082F02LogP0 * (q11EdgeS002G030082F02LogY ^ 2)) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19218456428210085315049 : Int) * 923292258242714367312361 = (19218456428210085315049 : Int) * 923292258242714367312361 := rfl
  have hBridge19 : (q11EdgeS002G030082F02LogP0 * (q11EdgeS002G030082F02LogY ^ 2)) = q11EdgeS002G030082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 0 q11EdgeS002G030082F02LogP0 q11EdgeS002G030082F02LogP1 q11EdgeS002G030082F02LogP0_exact hBridge19
theorem q11EdgeS002G030082F02LogP2_exact : (q11EdgeS002G030082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082F02LogP2 := by
  have hBridge1 : q11EdgeS002G030082F02LogP2 = N3.frac (369349067483009550130907854209543237585872401) (852468594130931156548652622102115693878543394321) := rfl
  have hBridge2 : q11EdgeS002G030082F02LogP1 = N3.frac (19218456428210085315049) (923292258242714367312361) := rfl
  have hBridge3 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt4 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge8 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge10 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge9.trans hBridge8
  have hInt11 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (852468594130931156548652622102115693878543394321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19218456428210085315049 : Int) * (19218456428210085315049 : Int) * (852468594130931156548652622102115693878543394321 : Int) = (369349067483009550130907854209543237585872401 : Int) * 923292258242714367312361 * 923292258242714367312361 := rfl
  have hBridge15 : (q11EdgeS002G030082F02LogP1 * (q11EdgeS002G030082F02LogY ^ 2)) = N3.frac (369349067483009550130907854209543237585872401) (852468594130931156548652622102115693878543394321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (852468594130931156548652622102115693878543394321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (852468594130931156548652622102115693878543394321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (369349067483009550130907854209543237585872401 : Int) * 852468594130931156548652622102115693878543394321 = (369349067483009550130907854209543237585872401 : Int) * 852468594130931156548652622102115693878543394321 := rfl
  have hBridge19 : (q11EdgeS002G030082F02LogP1 * (q11EdgeS002G030082F02LogY ^ 2)) = q11EdgeS002G030082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 1 q11EdgeS002G030082F02LogP1 q11EdgeS002G030082F02LogP2 q11EdgeS002G030082F02LogP1_exact hBridge19
theorem q11EdgeS002G030082F02LogP3_exact : (q11EdgeS002G030082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082F02LogP3 := by
  have hBridge1 : q11EdgeS002G030082F02LogP3 = N3.frac (7098318960222245484703956715003010629070141098916859089555599062649) (787077653356139350650503779631899018445456009986555861908248603000501881) := rfl
  have hBridge2 : q11EdgeS002G030082F02LogP2 = N3.frac (369349067483009550130907854209543237585872401) (852468594130931156548652622102115693878543394321) := rfl
  have hBridge3 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt4 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge8 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge10 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge9.trans hBridge8
  have hInt11 : (852468594130931156548652622102115693878543394321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (787077653356139350650503779631899018445456009986555861908248603000501881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (369349067483009550130907854209543237585872401 : Int) * (19218456428210085315049 : Int) * (787077653356139350650503779631899018445456009986555861908248603000501881 : Int) = (7098318960222245484703956715003010629070141098916859089555599062649 : Int) * 852468594130931156548652622102115693878543394321 * 923292258242714367312361 := rfl
  have hBridge15 : (q11EdgeS002G030082F02LogP2 * (q11EdgeS002G030082F02LogY ^ 2)) = N3.frac (7098318960222245484703956715003010629070141098916859089555599062649) (787077653356139350650503779631899018445456009986555861908248603000501881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (787077653356139350650503779631899018445456009986555861908248603000501881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (787077653356139350650503779631899018445456009986555861908248603000501881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7098318960222245484703956715003010629070141098916859089555599062649 : Int) * 787077653356139350650503779631899018445456009986555861908248603000501881 = (7098318960222245484703956715003010629070141098916859089555599062649 : Int) * 787077653356139350650503779631899018445456009986555861908248603000501881 := rfl
  have hBridge19 : (q11EdgeS002G030082F02LogP2 * (q11EdgeS002G030082F02LogY ^ 2)) = q11EdgeS002G030082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 2 q11EdgeS002G030082F02LogP2 q11EdgeS002G030082F02LogP3 q11EdgeS002G030082F02LogP2_exact hBridge19
theorem q11EdgeS002G030082F02LogP4_exact : (q11EdgeS002G030082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082F02LogP4 := by
  have hBridge1 : q11EdgeS002G030082F02LogP4 = N3.frac (136418733650568742619179313148195622120573643458337390677924861883444276092250544253504801) (726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041) := rfl
  have hBridge2 : q11EdgeS002G030082F02LogP3 = N3.frac (7098318960222245484703956715003010629070141098916859089555599062649) (787077653356139350650503779631899018445456009986555861908248603000501881) := rfl
  have hBridge3 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt4 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge8 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge10 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge9.trans hBridge8
  have hInt11 : (787077653356139350650503779631899018445456009986555861908248603000501881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7098318960222245484703956715003010629070141098916859089555599062649 : Int) * (19218456428210085315049 : Int) * (726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041 : Int) = (136418733650568742619179313148195622120573643458337390677924861883444276092250544253504801 : Int) * 787077653356139350650503779631899018445456009986555861908248603000501881 * 923292258242714367312361 := rfl
  have hBridge15 : (q11EdgeS002G030082F02LogP3 * (q11EdgeS002G030082F02LogY ^ 2)) = N3.frac (136418733650568742619179313148195622120573643458337390677924861883444276092250544253504801) (726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136418733650568742619179313148195622120573643458337390677924861883444276092250544253504801 : Int) * 726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041 = (136418733650568742619179313148195622120573643458337390677924861883444276092250544253504801 : Int) * 726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041 := rfl
  have hBridge19 : (q11EdgeS002G030082F02LogP3 * (q11EdgeS002G030082F02LogY ^ 2)) = q11EdgeS002G030082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 3 q11EdgeS002G030082F02LogP3 q11EdgeS002G030082F02LogP4 q11EdgeS002G030082F02LogP3_exact hBridge19
theorem q11EdgeS002G030082F02LogP5_exact : (q11EdgeS002G030082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082F02LogP5 := by
  have hBridge1 : q11EdgeS002G030082F02LogP5 = N3.frac (2621757488655052330083009579028747149977159634468347643417462948191200274943252395455343998484250100640519050249) (670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801) := rfl
  have hBridge2 : q11EdgeS002G030082F02LogP4 = N3.frac (136418733650568742619179313148195622120573643458337390677924861883444276092250544253504801) (726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041) := rfl
  have hBridge3 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt4 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge8 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge10 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge9.trans hBridge8
  have hInt11 : (726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136418733650568742619179313148195622120573643458337390677924861883444276092250544253504801 : Int) * (19218456428210085315049 : Int) * (670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801 : Int) = (2621757488655052330083009579028747149977159634468347643417462948191200274943252395455343998484250100640519050249 : Int) * 726702703979566233884790554470775560381494603679667500175276710758289504179160854611064095051041 * 923292258242714367312361 := rfl
  have hBridge15 : (q11EdgeS002G030082F02LogP4 * (q11EdgeS002G030082F02LogY ^ 2)) = N3.frac (2621757488655052330083009579028747149977159634468347643417462948191200274943252395455343998484250100640519050249) (670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2621757488655052330083009579028747149977159634468347643417462948191200274943252395455343998484250100640519050249 : Int) * 670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801 = (2621757488655052330083009579028747149977159634468347643417462948191200274943252395455343998484250100640519050249 : Int) * 670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801 := rfl
  have hBridge19 : (q11EdgeS002G030082F02LogP4 * (q11EdgeS002G030082F02LogY ^ 2)) = q11EdgeS002G030082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 4 q11EdgeS002G030082F02LogP4 q11EdgeS002G030082F02LogP5 q11EdgeS002G030082F02LogP4_exact hBridge19
theorem q11EdgeS002G030082F02LogP6_exact : (q11EdgeS002G030082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082F02LogP6 := by
  have hBridge1 : q11EdgeS002G030082F02LogP6 = N3.frac (50386132061050620275746364929721670268997562838661058565136441178402818311517549009116062454716818483146665319371922451938447426897201) (619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161) := rfl
  have hBridge2 : q11EdgeS002G030082F02LogP5 = N3.frac (2621757488655052330083009579028747149977159634468347643417462948191200274943252395455343998484250100640519050249) (670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801) := rfl
  have hBridge3 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hInt4 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge8 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge10 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge9.trans hBridge8
  have hInt11 : (670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2621757488655052330083009579028747149977159634468347643417462948191200274943252395455343998484250100640519050249 : Int) * (19218456428210085315049 : Int) * (619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161 : Int) = (50386132061050620275746364929721670268997562838661058565136441178402818311517549009116062454716818483146665319371922451938447426897201 : Int) * 670958980628380480964626765604076540894285866568325980988397034026333304455067797657818029335412586874485840800285217801 * 923292258242714367312361 := rfl
  have hBridge15 : (q11EdgeS002G030082F02LogP5 * (q11EdgeS002G030082F02LogY ^ 2)) = N3.frac (50386132061050620275746364929721670268997562838661058565136441178402818311517549009116062454716818483146665319371922451938447426897201) (619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50386132061050620275746364929721670268997562838661058565136441178402818311517549009116062454716818483146665319371922451938447426897201 : Int) * 619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161 = (50386132061050620275746364929721670268997562838661058565136441178402818311517549009116062454716818483146665319371922451938447426897201 : Int) * 619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161 := rfl
  have hBridge19 : (q11EdgeS002G030082F02LogP5 * (q11EdgeS002G030082F02LogY ^ 2)) = q11EdgeS002G030082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02LogY ^ 2) 5 q11EdgeS002G030082F02LogP5 q11EdgeS002G030082F02LogP6 q11EdgeS002G030082F02LogP5_exact hBridge19
def q11EdgeS002G030082F02LogPositive : QI := ⟨((872781172035 : Rat) / 274877906944), ((3491124688195 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082F02LogPositive_exact : logPos q11EdgeS002G030082F02LogArgument q11EdgeS002G030082F02LogK = q11EdgeS002G030082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082F02LogArgument q11EdgeS002G030082F02LogK q11EdgeS002G030082F02LogDown q11EdgeS002G030082F02LogUp q11EdgeS002G030082F02LogY q11EdgeS002G030082F02LogH0 q11EdgeS002G030082F02LogP6 q11EdgeS002G030082F02LogPositive
    q11EdgeS002G030082F02LogDown_exact q11EdgeS002G030082F02LogUp_exact q11EdgeS002G030082F02LogY_exact q11EdgeS002G030082F02LogH0_exact q11EdgeS002G030082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F02LogDown = N3.frac (411125166381) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G030082F02LogUp = N3.frac (822250332763) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082F02LogY = N3.frac (-138630647507) (960880980269) := rfl
  have hBridge7 : q11EdgeS002G030082F02LogH0 = N3.frac (30405301590030338643478517498710739290078979875391591622828931992393645375625572793994922945620635525602291674296982220284) (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045) := rfl
  have hBridge8 : q11EdgeS002G030082F02LogP6 = N3.frac (50386132061050620275746364929721670268997562838661058565136441178402818311517549009116062454716818483146665319371922451938447426897201) (619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (411125166381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411125166380 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (960880980269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 960880980268 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-138630647507 : Int) * 1 < (0 : Int) * 960880980269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138630647506 rfl
  have hBridge16 : q11EdgeS002G030082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G030082F02LogY) = N3.frac (138630647507) (960880980269) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-138630647507) (960880980269))
  have hInt18 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-138630647507 : Int) * (30405301590030338643478517498710739290078979875391591622828931992393645375625572793994922945620635525602291674296982220284 : Int) * (29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105 : Int) = (-4215106647071522501919910903690699825478314481295558521856091765198798657255109391619279289221960452895092970970865794214037429431988 : Int) * 960880980269 * 30193154128277121643408204452183444340242863995574669144477866531184998700478050894601811320093566409351862836012834801045 := rfl
  have hBridge22 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogH0) = N3.frac (-4215106647071522501919910903690699825478314481295558521856091765198798657255109391619279289221960452895092970970865794214037429431988) (29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4215106647071522501919910903690699825478314481295558521856091765198798657255109391619279289221960452895092970970865794214037429431988 : Int) * (29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105 : Int) = (-8430213294143045003839821807381399650956628962591117043712183530397597314510218783238558578443920905790185941941731588428074858863976 : Int) * 1 * 29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogH0)) = N3.frac (-8430213294143045003839821807381399650956628962591117043712183530397597314510218783238558578443920905790185941941731588428074858863976) (29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595257342668676775408192549351667957465231820213615705632672977735561396086796633057124605710329378381165405978816242787493695173368213179149989480018545309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138630647507 : Int) * (50386132061050620275746364929721670268997562838661058565136441178402818311517549009116062454716818483146665319371922451938447426897201 : Int) * (595257342668676775408192549351667957465231820213615705632672977735561396086796633057124605710329378381165405978816242787493695173368213179149989480018545309 : Int) = (6985062112996659943530701457908831698680683004128503521790913176363600806599354254927365983811644412641607780072350560067618054099037022555927907 : Int) * 960880980269 * 619491232412607057628720313362371053666557128414917566678299899639077800336816641709903477421694144632490988709836016136512356434244737884538161 := rfl
  have hBridge32 : ((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) = N3.frac (6985062112996659943530701457908831698680683004128503521790913176363600806599354254927365983811644412641607780072350560067618054099037022555927907) (595257342668676775408192549351667957465231820213615705632672977735561396086796633057124605710329378381165405978816242787493695173368213179149989480018545309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (960880980269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-138630647507 : Int) * (-138630647507 : Int) * (923292258242714367312361 : Int) = (19218456428210085315049 : Int) * 960880980269 * 960880980269 := rfl
  have hBridge37 : (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) = N3.frac (19218456428210085315049) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G030082F02LogY ^ 2) = (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogY) := pow_two q11EdgeS002G030082F02LogY
  have hBridge39 : (q11EdgeS002G030082F02LogY ^ 2) = N3.frac (19218456428210085315049) (923292258242714367312361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 923292258242714367312361 - (19218456428210085315049 : Int) * 1) * (923292258242714367312361 : Int) = (904073801814504281997312 : Int) * 1 * 923292258242714367312361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2)) = N3.frac (904073801814504281997312) (923292258242714367312361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (595257342668676775408192549351667957465231820213615705632672977735561396086796633057124605710329378381165405978816242787493695173368213179149989480018545309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (923292258242714367312361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (582866978510935982050807050093811999513811692351792427263164160795590856786632215168180211132682686087086679199233321550857685153838825165805775033705955328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (904073801814504281997312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6985062112996659943530701457908831698680683004128503521790913176363600806599354254927365983811644412641607780072350560067618054099037022555927907 : Int) * 923292258242714367312361 * (582866978510935982050807050093811999513811692351792427263164160795590856786632215168180211132682686087086679199233321550857685153838825165805775033705955328 : Int) = (6985062112996659943530701457908831698680683004128503521790913176363600806599354254927365983811644412641607780072350560067618054099037022555927907 : Int) * 595257342668676775408192549351667957465231820213615705632672977735561396086796633057124605710329378381165405978816242787493695173368213179149989480018545309 * (904073801814504281997312 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) / ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2))) = N3.frac (6985062112996659943530701457908831698680683004128503521790913176363600806599354254927365983811644412641607780072350560067618054099037022555927907) (582866978510935982050807050093811999513811692351792427263164160795590856786632215168180211132682686087086679199233321550857685153838825165805775033705955328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (582866978510935982050807050093811999513811692351792427263164160795590856786632215168180211132682686087086679199233321550857685153838825165805775033705955328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (291433489255467991025403525046905999756905846175896213631582080397795428393316107584090105566341343043543339599616660775428842576919412582902887516852977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6985062112996659943530701457908831698680683004128503521790913176363600806599354254927365983811644412641607780072350560067618054099037022555927907 : Int) * (291433489255467991025403525046905999756905846175896213631582080397795428393316107584090105566341343043543339599616660775428842576919412582902887516852977664 : Int) = (6985062112996659943530701457908831698680683004128503521790913176363600806599354254927365983811644412641607780072350560067618054099037022555927907 : Int) * 1 * 582866978510935982050807050093811999513811692351792427263164160795590856786632215168180211132682686087086679199233321550857685153838825165805775033705955328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) / ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2)))) = N3.frac (6985062112996659943530701457908831698680683004128503521790913176363600806599354254927365983811644412641607780072350560067618054099037022555927907) (291433489255467991025403525046905999756905846175896213631582080397795428393316107584090105566341343043543339599616660775428842576919412582902887516852977664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G030082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G030082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G030082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G030082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((822250332763 : Int) * 549755813888 - (411125166381 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G030082F02LogUp - q11EdgeS002G030082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822250332762 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (411125166381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (822250332762 : Int) = (1 : Int) * 1099511627776 * (411125166381 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G030082F02LogUp - q11EdgeS002G030082F02LogDown) / q11EdgeS002G030082F02LogDown) = N3.frac (1) (822250332762) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (291433489255467991025403525046905999756905846175896213631582080397795428393316107584090105566341343043543339599616660775428842576919412582902887516852977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8430213294143045003839821807381399650956628962591117043712183530397597314510218783238558578443920905790185941941731588428074858863976 : Int) * 291433489255467991025403525046905999756905846175896213631582080397795428393316107584090105566341343043543339599616660775428842576919412582902887516852977664 - (6985062112996659943530701457908831698680683004128503521790913176363600806599354254927365983811644412641607780072350560067618054099037022555927907 : Int) * 29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105) * (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 : Int) = (-1270255830595289025122566992381889961601839244512822991495038909985441128289098641191430969473607916457534256557056513628571426104861366035541462392439857357 : Int) * 29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105 * 291433489255467991025403525046905999756905846175896213631582080397795428393316107584090105566341343043543339599616660775428842576919412582902887516852977664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) / ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2))))) = N3.frac (-1270255830595289025122566992381889961601839244512822991495038909985441128289098641191430969473607916457534256557056513628571426104861366035541462392439857357) (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G030082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1270255830595289025122566992381889961601839244512822991495038909985441128289098641191430969473607916457534256557056513628571426104861366035541462392439857357 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960) * (83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000 : Int) = (264744124875408505258825069966920878279058083078231299473247390817176235602532110978555266831532135681673179123380775134965452938952402276355396221645478762147295332192807 : Int) * 4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) / ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2))))) + ((q11EdgeS002G030082F02LogK : Rat) * L2.lo)) = N3.frac (264744124875408505258825069966920878279058083078231299473247390817176235602532110978555266831532135681673179123380775134965452938952402276355396221645478762147295332192807) (83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (291433489255467991025403525046905999756905846175896213631582080397795428393316107584090105566341343043543339599616660775428842576919412582902887516852977664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8430213294143045003839821807381399650956628962591117043712183530397597314510218783238558578443920905790185941941731588428074858863976 : Int) * 291433489255467991025403525046905999756905846175896213631582080397795428393316107584090105566341343043543339599616660775428842576919412582902887516852977664 + (6985062112996659943530701457908831698680683004128503521790913176363600806599354254927365983811644412641607780072350560067618054099037022555927907 : Int) * 29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105) * (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 : Int) = (-1270255830385737161732667194075968917864574293552402501371183804331713732998190616993450341825786936943184924177808280226400909302832824412570351715762020147 : Int) * 29012027536191924816803831756131198135065363121599834165531239980658788209502840662523460861674487028218268490809243099093677185581105 * 291433489255467991025403525046905999756905846175896213631582080397795428393316107584090105566341343043543339599616660775428842576919412582902887516852977664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) / ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2))))) = N3.frac (-1270255830385737161732667194075968917864574293552402501371183804331713732998190616993450341825786936943184924177808280226400909302832824412570351715762020147) (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822250332762 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1270255830385737161732667194075968917864574293552402501371183804331713732998190616993450341825786936943184924177808280226400909302832824412570351715762020147 : Int) * 822250332762 + (1 : Int) * 4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960) * (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 : Int) = (-1270255830380420651462433774408023819255931317830785352552852678616941247614371644496605324351029081487883467043567269354175929006934327100465725849925558067 : Int) * 4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 * 822250332762 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) / ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2))))) + ((q11EdgeS002G030082F02LogUp - q11EdgeS002G030082F02LogDown) / q11EdgeS002G030082F02LogDown)) = N3.frac (-1270255830380420651462433774408023819255931317830785352552852678616941247614371644496605324351029081487883467043567269354175929006934327100465725849925558067) (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G030082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1270255830380420651462433774408023819255931317830785352552852678616941247614371644496605324351029081487883467043567269354175929006934327100465725849925558067 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960) * (83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000 : Int) = (264744124879506794246594973715776969619558212607431959967554988355775099141218780380194448011572066846194540425393501823401221973679466189571660941337389605685917550587353 : Int) * 4371502338832019865381052875703589996353587692638443204473731205966931425899741613761351583495120145653150093994249911631432638653791188743543312752794664960 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) / ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2))))) + ((q11EdgeS002G030082F02LogUp - q11EdgeS002G030082F02LogDown) / q11EdgeS002G030082F02LogDown)) + ((q11EdgeS002G030082F02LogK : Rat) * L2.hi)) = N3.frac (264744124879506794246594973715776969619558212607431959967554988355775099141218780380194448011572066846194540425393501823401221973679466189571660941337389605685917550587353) (83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3491124688140 : Int) * 83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000 ≤ (264744124875408505258825069966920878279058083078231299473247390817176235602532110978555266831532135681673179123380775134965452938952402276355396221645478762147295332192807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13960651693608342222999644222336242839162037928660310588259671481338336150571714857176996165642668293842325849505131507224400255789238227420840457522223775119880048607232 rfl
  have hInt115 : (264744124875408505258825069966920878279058083078231299473247390817176235602532110978555266831532135681673179123380775134965452938952402276355396221645478762147295332192807 : Int) * 1099511627776 < ((3491124688140 : Int)+1) * 83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69419138399470649960324270795813895946268635530172300581054354511378098822186418339870267618672825206927291116632752854642219591580741416277724315136976224880119951392767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) / ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2))))) + ((q11EdgeS002G030082F02LogK : Rat) * L2.lo))) = N3.frac (3491124688140) 1099511627776 := root129_rdn_cert (3491124688140 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3491124688195 : Int)-1) * 83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000 < (264744124879506794246594973715776969619558212607431959967554988355775099141218780380194448011572066846194540425393501823401221973679466189571660941337389605685917550587353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17568382706684991371113921008464041016168415382182659154029707599726270649900544102113987194479244351710875948269782561557243599413958934671595532941191046427321909116927 rfl
  have hInt119 : (264744124879506794246594973715776969619558212607431959967554988355775099141218780380194448011572066846194540425393501823401221973679466189571660941337389605685917550587353 : Int) * 1099511627776 ≤ (3491124688195 : Int) * 83379790093078992183323915018150138785430673458832611169314025992716434972758133197047263784315493500769616966137884361866619847369979643698564772659200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65811407386394000812209994009686097769262258076649952015284318392990164322857589094933276589836249149058741017868101800309376247956020709026969239718008953572678090883072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) / ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2))))) + ((q11EdgeS002G030082F02LogUp - q11EdgeS002G030082F02LogDown) / q11EdgeS002G030082F02LogDown)) + ((q11EdgeS002G030082F02LogK : Rat) * L2.hi))) = N3.frac (3491124688195) 1099511627776 := root129_rup_cert (3491124688195 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G030082F02LogPositive.lo = N3.frac (872781172035) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G030082F02LogPositive.hi = N3.frac (3491124688195) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3491124688140 : Int) * 274877906944 = (872781172035 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) / ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2))))) + ((q11EdgeS002G030082F02LogK : Rat) * L2.lo))) = q11EdgeS002G030082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3491124688195 : Int) * 1099511627776 = (3491124688195 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G030082F02LogY * q11EdgeS002G030082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082F02LogY) * q11EdgeS002G030082F02LogP6) / ((1 : Rat) - (q11EdgeS002G030082F02LogY ^ 2))))) + ((q11EdgeS002G030082F02LogUp - q11EdgeS002G030082F02LogDown) / q11EdgeS002G030082F02LogDown)) + ((q11EdgeS002G030082F02LogK : Rat) * L2.hi))) = q11EdgeS002G030082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G030082F02LogValue : QI := ⟨((872781172035 : Rat) / 274877906944), ((3491124688195 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082F02LogValue_exact : logI q11EdgeS002G030082F02LogArgument = q11EdgeS002G030082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082F02LogArgument q11EdgeS002G030082F02LogK q11EdgeS002G030082F02LogPositive q11EdgeS002G030082F02LogValue q11EdgeS002G030082F02LogK_exact q11EdgeS002G030082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F02LogArgument = N3.frac (2370832052440368584610847563705385629575561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (2370832052440368584610847563705385629575561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2370832052440368584610847563705385629575560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082F02LogPositive.lo = N3.frac (872781172035) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G030082F02LogPositive.hi = N3.frac (3491124688195) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G030082F02LogValue.lo = N3.frac (872781172035) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G030082F02LogValue.hi = N3.frac (3491124688195) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (872781172035 : Int) * 274877906944 = (872781172035 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G030082F02LogPositive.lo = q11EdgeS002G030082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3491124688195 : Int) * 1099511627776 = (3491124688195 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G030082F02LogPositive.hi = q11EdgeS002G030082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082F02AtanMagnitude : Rat := ((1538549910088668699581 : Rat) / 60796600287500000000)
def q11EdgeS002G030082F02AtanReduced : Rat := ((60796600287500000000 : Rat) / 1538549910088668699581)
def q11EdgeS002G030082F02AtanRatio : Rat := ((60796600287500000000 : Rat) / 1538549910088668699581)
def q11EdgeS002G030082F02AtanDown : Rat := ((21723887053 : Rat) / 549755813888)
def q11EdgeS002G030082F02AtanUp : Rat := ((43447774107 : Rat) / 1099511627776)
def q11EdgeS002G030082F02AtanIndex : Nat := 0
theorem q11EdgeS002G030082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082F02AtanArgument = q11EdgeS002G030082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082F02AtanArgument = N3.frac (1538549910088668699581) (60796600287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (0 : Int) * 60796600287500000000 ≤ (1538549910088668699581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1538549910088668699581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082F02AtanMagnitude = N3.frac (1538549910088668699581) (60796600287500000000) := rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1538549910088668699581 : Int) * 60796600287500000000 = (1538549910088668699581 : Int) * 60796600287500000000 := rfl
  have hBridge11 : q11EdgeS002G030082F02AtanArgument = q11EdgeS002G030082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082F02AtanMagnitude = q11EdgeS002G030082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G030082F02AtanMagnitude = N3.frac (1538549910088668699581) (60796600287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (1 : Int) * 60796600287500000000 < (1538549910088668699581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477753309801168699580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1538549910088668699581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1538549910088668699581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60796600287500000000 * (1538549910088668699581 : Int) = (60796600287500000000 : Int) * 1 * (1538549910088668699581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082F02AtanMagnitude) = N3.frac (60796600287500000000) (1538549910088668699581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082F02AtanReduced = N3.frac (60796600287500000000) (1538549910088668699581) := rfl
  have hInt14 : (1538549910088668699581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1538549910088668699581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60796600287500000000 : Int) * 1538549910088668699581 = (60796600287500000000 : Int) * 1538549910088668699581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082F02AtanMagnitude) = q11EdgeS002G030082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082F02AtanIndex_exact : atIdx q11EdgeS002G030082F02AtanReduced = q11EdgeS002G030082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G030082F02AtanReduced = N3.frac (60796600287500000000) (1538549910088668699581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1538549910088668699581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1538549910088668699580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60796600287500000000 : Int) * 8 < (1 : Int) * 1538549910088668699581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1052177107788668699580 rfl
  have hBridge13 : q11EdgeS002G030082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G030082F02AtanIndex]
theorem q11EdgeS002G030082F02AtanRatio_exact : (q11EdgeS002G030082F02AtanReduced - (q11EdgeS002G030082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082F02AtanReduced * ((q11EdgeS002G030082F02AtanIndex : Rat) / 4)) = q11EdgeS002G030082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G030082F02AtanReduced = N3.frac (60796600287500000000) (1538549910088668699581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G030082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G030082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1538549910088668699581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1538549910088668699581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60796600287500000000 : Int) * 1 - (0 : Int) * 1538549910088668699581) * (1538549910088668699581 : Int) = (60796600287500000000 : Int) * 1538549910088668699581 * 1 := rfl
  have hBridge16 : (q11EdgeS002G030082F02AtanReduced - ((q11EdgeS002G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (60796600287500000000) (1538549910088668699581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1538549910088668699581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60796600287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1538549910088668699581 * 1 := rfl
  have hBridge22 : (q11EdgeS002G030082F02AtanReduced * ((q11EdgeS002G030082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082F02AtanReduced * ((q11EdgeS002G030082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1538549910088668699581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1538549910088668699581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60796600287500000000 : Int) * 1 * (1538549910088668699581 : Int) = (60796600287500000000 : Int) * 1538549910088668699581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082F02AtanReduced - ((q11EdgeS002G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082F02AtanReduced * ((q11EdgeS002G030082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60796600287500000000) (1538549910088668699581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082F02AtanRatio = N3.frac (60796600287500000000) (1538549910088668699581) := rfl
  have hInt35 : (1538549910088668699581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1538549910088668699581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60796600287500000000 : Int) * 1538549910088668699581 = (60796600287500000000 : Int) * 1538549910088668699581 := rfl
  have hBridge38 : ((q11EdgeS002G030082F02AtanReduced - ((q11EdgeS002G030082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082F02AtanReduced * ((q11EdgeS002G030082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082F02AtanDown_exact : rdn q11EdgeS002G030082F02AtanRatio = q11EdgeS002G030082F02AtanDown := by
  have hBridge1 : q11EdgeS002G030082F02AtanRatio = N3.frac (60796600287500000000) (1538549910088668699581) := rfl
  have hInt2 : 0 < (1538549910088668699581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43447774106 : Int) * 1538549910088668699581 ≤ (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016866495931935150414 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 < ((43447774106 : Int)+1) * 1538549910088668699581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521683414156733549166 rfl
  have hBridge5 : (rdn q11EdgeS002G030082F02AtanRatio) = N3.frac (43447774106) 1099511627776 := root129_rdn_cert (43447774106 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43447774106 : Int) * 549755813888 = (21723887053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082F02AtanRatio) = q11EdgeS002G030082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082F02AtanUp_exact : rup q11EdgeS002G030082F02AtanRatio = q11EdgeS002G030082F02AtanUp := by
  have hBridge1 : q11EdgeS002G030082F02AtanRatio = N3.frac (60796600287500000000) (1538549910088668699581) := rfl
  have hInt2 : 0 < (1538549910088668699581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43447774107 : Int)-1) * 1538549910088668699581 < (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016866495931935150413 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 ≤ (43447774107 : Int) * 1538549910088668699581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 521683414156733549167 rfl
  have hBridge5 : (rup q11EdgeS002G030082F02AtanRatio) = N3.frac (43447774107) 1099511627776 := root129_rup_cert (43447774107 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082F02AtanUp = N3.frac (43447774107) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43447774107 : Int) * 1099511627776 = (43447774107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082F02AtanRatio) = q11EdgeS002G030082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082F02AtanH0 : Rat := ((793931381822084035952290341799844306512753005032587325142192565579199032998109779502825344539213141430422482122306124967 : Rat) / (315 * 2 ^ 390))
def q11EdgeS002G030082F02AtanH1 : Rat := ((875268552236773625889080661329588072419381902306721954802542364641112644684093278528682879801777 : Rat) / (315 * 2 ^ 312))
def q11EdgeS002G030082F02AtanH2 : Rat := ((1737302587823349875534816898788731578784392945086783218185348765232342967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS002G030082F02AtanH3 : Rat := ((821097527694987944369205802940721265681059817325 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G030082F02AtanH4 : Rat := ((301845332592909701928973 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G030082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082F02AtanP1 : Rat := ((471927268691501024809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G030082F02AtanP2 : Rat := ((222715346934620203392796850935897233486481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G030082F02AtanP3 : Rat := ((105105445374535377850748796108496265718954040985717563547107129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G030082F02AtanP4 : Rat := ((49602125760208240827949173717790506625996195276556011301598140417348732850809763361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G030082F02AtanP5 : Rat := ((23408595731307419000909008321268205063959186102307256776813701428184267375629834939755743217634280223049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G030082F02AtanP6 : Rat := ((11047154647379440254768940858198708467814896473041172767951194240534884230424485588748768296684286499947501094939464602622641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G030082F02AtanH6_exact : hsum (-q11EdgeS002G030082F02AtanDown ^ 2) 6 0 = q11EdgeS002G030082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge8 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (-471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082F02AtanH5_exact : hsum (-q11EdgeS002G030082F02AtanDown ^ 2) 5 1 = q11EdgeS002G030082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge8 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (-471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-471927268691501024809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH6)) = q11EdgeS002G030082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F02AtanDown ^ 2) 5 0 q11EdgeS002G030082F02AtanH6 q11EdgeS002G030082F02AtanH5 q11EdgeS002G030082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_923b6d387aa41396 : q11EdgeS002G030082F02AtanH4 = N3.frac (301845332592909701928973) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanH4_exact : hsum (-q11EdgeS002G030082F02AtanDown ^ 2) 4 2 = q11EdgeS002G030082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge8 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (-471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F02AtanH4 = N3.frac (301845332592909701928973) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_923b6d387aa41396
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-471927268691501024809 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-42902478971954638619 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH5) = N3.frac (-42902478971954638619) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-42902478971954638619 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301845332592909701928973 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH5)) = N3.frac (301845332592909701928973) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301845332592909701928973 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301845332592909701928973 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH5)) = q11EdgeS002G030082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F02AtanDown ^ 2) 4 1 q11EdgeS002G030082F02AtanH5 q11EdgeS002G030082F02AtanH4 q11EdgeS002G030082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0cd9f11b3c40cc6a : q11EdgeS002G030082F02AtanH3 = N3.frac (821097527694987944369205802940721265681059817325) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanH3_exact : hsum (-q11EdgeS002G030082F02AtanDown ^ 2) 3 3 = q11EdgeS002G030082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge8 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (-471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F02AtanH3 = N3.frac (821097527694987944369205802940721265681059817325) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0cd9f11b3c40cc6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F02AtanH4 = N3.frac (301845332592909701928973) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_923b6d387aa41396
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-471927268691501024809 : Int) * (301845332592909701928973 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-142449043377849588623845066026847553628891157 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH4) = N3.frac (-142449043377849588623845066026847553628891157) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-142449043377849588623845066026847553628891157 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821097527694987944369205802940721265681059817325 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH4)) = N3.frac (821097527694987944369205802940721265681059817325) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821097527694987944369205802940721265681059817325 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821097527694987944369205802940721265681059817325 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH4)) = q11EdgeS002G030082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F02AtanDown ^ 2) 3 2 q11EdgeS002G030082F02AtanH4 q11EdgeS002G030082F02AtanH3 q11EdgeS002G030082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8fd4ac4514190f08 : q11EdgeS002G030082F02AtanH2 = N3.frac (1737302587823349875534816898788731578784392945086783218185348765232342967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanH2_exact : hsum (-q11EdgeS002G030082F02AtanDown ^ 2) 2 4 = q11EdgeS002G030082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge8 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (-471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F02AtanH2 = N3.frac (1737302587823349875534816898788731578784392945086783218185348765232342967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8fd4ac4514190f08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F02AtanH3 = N3.frac (821097527694987944369205802940721265681059817325) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0cd9f11b3c40cc6a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-471927268691501024809 : Int) * (821097527694987944369205802940721265681059817325 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-387498313574439779748315701015767046657303180030838743121467833015925 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH3) = N3.frac (-387498313574439779748315701015767046657303180030838743121467833015925) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-387498313574439779748315701015767046657303180030838743121467833015925 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1737302587823349875534816898788731578784392945086783218185348765232342967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH3)) = N3.frac (1737302587823349875534816898788731578784392945086783218185348765232342967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1737302587823349875534816898788731578784392945086783218185348765232342967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1737302587823349875534816898788731578784392945086783218185348765232342967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH3)) = q11EdgeS002G030082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F02AtanDown ^ 2) 2 3 q11EdgeS002G030082F02AtanH3 q11EdgeS002G030082F02AtanH2 q11EdgeS002G030082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d6c5561a293b86f6 : q11EdgeS002G030082F02AtanH1 = N3.frac (875268552236773625889080661329588072419381902306721954802542364641112644684093278528682879801777) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanH1_exact : hsum (-q11EdgeS002G030082F02AtanDown ^ 2) 1 5 = q11EdgeS002G030082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge8 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (-471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F02AtanH1 = N3.frac (875268552236773625889080661329588072419381902306721954802542364641112644684093278528682879801777) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d6c5561a293b86f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F02AtanH2 = N3.frac (1737302587823349875534816898788731578784392945086783218185348765232342967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8fd4ac4514190f08
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-471927268691501024809 : Int) * (1737302587823349875534816898788731578784392945086783218185348765232342967 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-819880465162150093252460341517287085633624441123907871048919817219664718122572066672663668303 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH2) = N3.frac (-819880465162150093252460341517287085633624441123907871048919817219664718122572066672663668303) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-819880465162150093252460341517287085633624441123907871048919817219664718122572066672663668303 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875268552236773625889080661329588072419381902306721954802542364641112644684093278528682879801777 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH2)) = N3.frac (875268552236773625889080661329588072419381902306721954802542364641112644684093278528682879801777) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875268552236773625889080661329588072419381902306721954802542364641112644684093278528682879801777 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875268552236773625889080661329588072419381902306721954802542364641112644684093278528682879801777 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH2)) = q11EdgeS002G030082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F02AtanDown ^ 2) 1 4 q11EdgeS002G030082F02AtanH2 q11EdgeS002G030082F02AtanH1 q11EdgeS002G030082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_59ef7dbb80402452 : q11EdgeS002G030082F02AtanH0 = N3.frac (793931381822084035952290341799844306512753005032587325142192565579199032998109779502825344539213141430422482122306124967) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanH0_exact : hsum (-q11EdgeS002G030082F02AtanDown ^ 2) 0 6 = q11EdgeS002G030082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge8 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (-471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F02AtanH0 = N3.frac (793931381822084035952290341799844306512753005032587325142192565579199032998109779502825344539213141430422482122306124967) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_59ef7dbb80402452
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F02AtanH1 = N3.frac (875268552236773625889080661329588072419381902306721954802542364641112644684093278528682879801777) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d6c5561a293b86f6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-471927268691501024809 : Int) * (875268552236773625889080661329588072419381902306721954802542364641112644684093278528682879801777 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-413063097228664967255106619050947797654538659996079683645029450394717915273986423286263159266757888239138162279285593 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH1) = N3.frac (-413063097228664967255106619050947797654538659996079683645029450394717915273986423286263159266757888239138162279285593) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-413063097228664967255106619050947797654538659996079683645029450394717915273986423286263159266757888239138162279285593 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793931381822084035952290341799844306512753005032587325142192565579199032998109779502825344539213141430422482122306124967 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH1)) = N3.frac (793931381822084035952290341799844306512753005032587325142192565579199032998109779502825344539213141430422482122306124967) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793931381822084035952290341799844306512753005032587325142192565579199032998109779502825344539213141430422482122306124967 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793931381822084035952290341799844306512753005032587325142192565579199032998109779502825344539213141430422482122306124967 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082F02AtanDown ^ 2)) * q11EdgeS002G030082F02AtanH1)) = q11EdgeS002G030082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F02AtanDown ^ 2) 0 5 q11EdgeS002G030082F02AtanH1 q11EdgeS002G030082F02AtanH0 q11EdgeS002G030082F02AtanH1_exact hBridge33
theorem q11EdgeS002G030082F02AtanP0_exact : (q11EdgeS002G030082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G030082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_67c517e96d4f8963 : q11EdgeS002G030082F02AtanP1 = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanP1_exact : (q11EdgeS002G030082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G030082F02AtanP1 = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_67c517e96d4f8963
  have hBridge2 : q11EdgeS002G030082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge10 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (471927268691501024809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F02AtanP0 * (q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (471927268691501024809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (471927268691501024809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F02AtanP0 * (q11EdgeS002G030082F02AtanDown ^ 2)) = q11EdgeS002G030082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02AtanDown ^ 2) 0 q11EdgeS002G030082F02AtanP0 q11EdgeS002G030082F02AtanP1 q11EdgeS002G030082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f09d8f08445283c2 : q11EdgeS002G030082F02AtanP2 = N3.frac (222715346934620203392796850935897233486481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanP2_exact : (q11EdgeS002G030082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G030082F02AtanP2 = N3.frac (222715346934620203392796850935897233486481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f09d8f08445283c2
  have hBridge2 : q11EdgeS002G030082F02AtanP1 = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_67c517e96d4f8963
  have hBridge3 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge10 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (471927268691501024809 : Int) * (471927268691501024809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (222715346934620203392796850935897233486481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F02AtanP1 * (q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (222715346934620203392796850935897233486481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222715346934620203392796850935897233486481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (222715346934620203392796850935897233486481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F02AtanP1 * (q11EdgeS002G030082F02AtanDown ^ 2)) = q11EdgeS002G030082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02AtanDown ^ 2) 1 q11EdgeS002G030082F02AtanP1 q11EdgeS002G030082F02AtanP2 q11EdgeS002G030082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99ed594be49dfcb0 : q11EdgeS002G030082F02AtanP3 = N3.frac (105105445374535377850748796108496265718954040985717563547107129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanP3_exact : (q11EdgeS002G030082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G030082F02AtanP3 = N3.frac (105105445374535377850748796108496265718954040985717563547107129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_99ed594be49dfcb0
  have hBridge2 : q11EdgeS002G030082F02AtanP2 = N3.frac (222715346934620203392796850935897233486481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f09d8f08445283c2
  have hBridge3 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge10 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222715346934620203392796850935897233486481 : Int) * (471927268691501024809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (105105445374535377850748796108496265718954040985717563547107129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F02AtanP2 * (q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (105105445374535377850748796108496265718954040985717563547107129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105105445374535377850748796108496265718954040985717563547107129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (105105445374535377850748796108496265718954040985717563547107129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F02AtanP2 * (q11EdgeS002G030082F02AtanDown ^ 2)) = q11EdgeS002G030082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02AtanDown ^ 2) 2 q11EdgeS002G030082F02AtanP2 q11EdgeS002G030082F02AtanP3 q11EdgeS002G030082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_047af8474dd460df : q11EdgeS002G030082F02AtanP4 = N3.frac (49602125760208240827949173717790506625996195276556011301598140417348732850809763361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanP4_exact : (q11EdgeS002G030082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G030082F02AtanP4 = N3.frac (49602125760208240827949173717790506625996195276556011301598140417348732850809763361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_047af8474dd460df
  have hBridge2 : q11EdgeS002G030082F02AtanP3 = N3.frac (105105445374535377850748796108496265718954040985717563547107129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_99ed594be49dfcb0
  have hBridge3 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge10 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105105445374535377850748796108496265718954040985717563547107129 : Int) * (471927268691501024809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (49602125760208240827949173717790506625996195276556011301598140417348732850809763361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F02AtanP3 * (q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (49602125760208240827949173717790506625996195276556011301598140417348732850809763361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49602125760208240827949173717790506625996195276556011301598140417348732850809763361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (49602125760208240827949173717790506625996195276556011301598140417348732850809763361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F02AtanP3 * (q11EdgeS002G030082F02AtanDown ^ 2)) = q11EdgeS002G030082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02AtanDown ^ 2) 3 q11EdgeS002G030082F02AtanP3 q11EdgeS002G030082F02AtanP4 q11EdgeS002G030082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b4bae43971e55345 : q11EdgeS002G030082F02AtanP5 = N3.frac (23408595731307419000909008321268205063959186102307256776813701428184267375629834939755743217634280223049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanP5_exact : (q11EdgeS002G030082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G030082F02AtanP5 = N3.frac (23408595731307419000909008321268205063959186102307256776813701428184267375629834939755743217634280223049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b4bae43971e55345
  have hBridge2 : q11EdgeS002G030082F02AtanP4 = N3.frac (49602125760208240827949173717790506625996195276556011301598140417348732850809763361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_047af8474dd460df
  have hBridge3 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge10 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49602125760208240827949173717790506625996195276556011301598140417348732850809763361 : Int) * (471927268691501024809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (23408595731307419000909008321268205063959186102307256776813701428184267375629834939755743217634280223049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F02AtanP4 * (q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (23408595731307419000909008321268205063959186102307256776813701428184267375629834939755743217634280223049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23408595731307419000909008321268205063959186102307256776813701428184267375629834939755743217634280223049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (23408595731307419000909008321268205063959186102307256776813701428184267375629834939755743217634280223049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F02AtanP4 * (q11EdgeS002G030082F02AtanDown ^ 2)) = q11EdgeS002G030082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02AtanDown ^ 2) 4 q11EdgeS002G030082F02AtanP4 q11EdgeS002G030082F02AtanP5 q11EdgeS002G030082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8464d8a56b2b16a5 : q11EdgeS002G030082F02AtanP6 = N3.frac (11047154647379440254768940858198708467814896473041172767951194240534884230424485588748768296684286499947501094939464602622641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanP6_exact : (q11EdgeS002G030082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G030082F02AtanP6 = N3.frac (11047154647379440254768940858198708467814896473041172767951194240534884230424485588748768296684286499947501094939464602622641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8464d8a56b2b16a5
  have hBridge2 : q11EdgeS002G030082F02AtanP5 = N3.frac (23408595731307419000909008321268205063959186102307256776813701428184267375629834939755743217634280223049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b4bae43971e55345
  have hBridge3 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21723887053 : Int) * (21723887053 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (471927268691501024809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F02AtanDown ^ 2) = (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanDown) := pow_two q11EdgeS002G030082F02AtanDown
  have hBridge10 : (q11EdgeS002G030082F02AtanDown ^ 2) = N3.frac (471927268691501024809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23408595731307419000909008321268205063959186102307256776813701428184267375629834939755743217634280223049 : Int) * (471927268691501024809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (11047154647379440254768940858198708467814896473041172767951194240534884230424485588748768296684286499947501094939464602622641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F02AtanP5 * (q11EdgeS002G030082F02AtanDown ^ 2)) = N3.frac (11047154647379440254768940858198708467814896473041172767951194240534884230424485588748768296684286499947501094939464602622641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11047154647379440254768940858198708467814896473041172767951194240534884230424485588748768296684286499947501094939464602622641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (11047154647379440254768940858198708467814896473041172767951194240534884230424485588748768296684286499947501094939464602622641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F02AtanP5 * (q11EdgeS002G030082F02AtanDown ^ 2)) = q11EdgeS002G030082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F02AtanDown ^ 2) 5 q11EdgeS002G030082F02AtanP5 q11EdgeS002G030082F02AtanP6 q11EdgeS002G030082F02AtanP5_exact hBridge19
def q11EdgeS002G030082F02AtanSeries : QI := ⟨((67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577 : Rat) / (4095 * 2 ^ 507)), ((67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS002G030082F02AtanShifted : QI := ⟨((67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577 : Rat) / (4095 * 2 ^ 507)), ((67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS002G030082F02AtanPositive : QI := ⟨((50113237058923573390657131022787364094471570472621484960963779240607143158516967736583025539136343406432037895365775638921955639387204094359596619575645113002882345818861 : Rat) / (78105926513671875 * 2 ^ 507)), ((50113237058953337439464422298007041571300958722748218965027767200136367300492838911653727627363723787511654960223229213754008020583118460351967680598690263533013941527827 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS002G030082F02AtanValue : QI := ⟨((420920911283 : Rat) / 274877906944), ((841841822567 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bbf662e7e34400ce : q11EdgeS002G030082F02AtanSeries.lo = N3.frac (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9e84338eb2f03c5 : q11EdgeS002G030082F02AtanSeries.hi = N3.frac (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanSeries_exact : atser q11EdgeS002G030082F02AtanRatio = q11EdgeS002G030082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082F02AtanRatio q11EdgeS002G030082F02AtanDown q11EdgeS002G030082F02AtanUp q11EdgeS002G030082F02AtanH0 q11EdgeS002G030082F02AtanP6 q11EdgeS002G030082F02AtanSeries
    q11EdgeS002G030082F02AtanDown_exact q11EdgeS002G030082F02AtanUp_exact q11EdgeS002G030082F02AtanH0_exact q11EdgeS002G030082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F02AtanDown = N3.frac (21723887053) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G030082F02AtanUp = N3.frac (43447774107) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082F02AtanH0 = N3.frac (793931381822084035952290341799844306512753005032587325142192565579199032998109779502825344539213141430422482122306124967) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_59ef7dbb80402452
  have hBridge7 : q11EdgeS002G030082F02AtanP6 = N3.frac (11047154647379440254768940858198708467814896473041172767951194240534884230424485588748768296684286499947501094939464602622641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8464d8a56b2b16a5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (21723887053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21723887053 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G030082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (21723887053 : Int) * (793931381822084035952290341799844306512753005032587325142192565579199032998109779502825344539213141430422482122306124967 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (17247275666535170938101946681922582447668158585414267635748378459418815319057756812414112279155676613927812859696889990673211352251 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanH0) = N3.frac (17247275666535170938101946681922582447668158585414267635748378459418815319057756812414112279155676613927812859696889990673211352251) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21723887053 : Int) * (11047154647379440254768940858198708467814896473041172767951194240534884230424485588748768296684286499947501094939464602622641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (239987139816695002528962015815945631785285496691234496629631121897843939328172351175604450070036634324752204216058758899665780664566973 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanP6) = N3.frac (239987139816695002528962015815945631785285496691234496629631121897843939328172351175604450070036634324752204216058758899665780664566973) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (239987139816695002528962015815945631785285496691234496629631121897843939328172351175604450070036634324752204216058758899665780664566973 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (239987139816695002528962015815945631785285496691234496629631121897843939328172351175604450070036634324752204216058758899665780664566973 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanP6) / (13 : Rat)) = N3.frac (239987139816695002528962015815945631785285496691234496629631121897843939328172351175604450070036634324752204216058758899665780664566973) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((17247275666535170938101946681922582447668158585414267635748378459418815319057756812414112279155676613927812859696889990673211352251 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (239987139816695002528962015815945631785285496691234496629631121897843939328172351175604450070036634324752204216058758899665780664566973 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanH0) - ((q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanP6) / (13 : Rat))) = N3.frac (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((17247275666535170938101946681922582447668158585414267635748378459418815319057756812414112279155676613927812859696889990673211352251 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (239987139816695002528962015815945631785285496691234496629631121897843939328172351175604450070036634324752204216058758899665780664566973 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (67764699831677814064978482199914117697268751186712060508880653601869637457995383658111220842280187867282034703289347696233650930917333872343048738662503567 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanH0) + ((q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanP6) / (13 : Rat))) = N3.frac (67764699831677814064978482199914117697268751186712060508880653601869637457995383658111220842280187867282034703289347696233650930917333872343048738662503567) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43447774107 : Int) * 549755813888 - (21723887053 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G030082F02AtanUp - q11EdgeS002G030082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((67764699831677814064978482199914117697268751186712060508880653601869637457995383658111220842280187867282034703289347696233650930917333872343048738662503567 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanH0) + ((q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G030082F02AtanUp - q11EdgeS002G030082F02AtanDown)) = N3.frac (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G030082F02AtanSeries.lo = N3.frac (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbf662e7e34400ce
  have hBridge52 : q11EdgeS002G030082F02AtanSeries.hi = N3.frac (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9e84338eb2f03c5
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanH0) - ((q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanP6) / (13 : Rat))) = q11EdgeS002G030082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanH0) + ((q11EdgeS002G030082F02AtanDown * q11EdgeS002G030082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G030082F02AtanUp - q11EdgeS002G030082F02AtanDown)) = q11EdgeS002G030082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dad8091bae4b8165 : q11EdgeS002G030082F02AtanShifted.lo = N3.frac (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e98ae64c0e97132 : q11EdgeS002G030082F02AtanShifted.hi = N3.frac (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanShifted_exact : atanS q11EdgeS002G030082F02AtanReduced = q11EdgeS002G030082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082F02AtanReduced q11EdgeS002G030082F02AtanRatio q11EdgeS002G030082F02AtanIndex q11EdgeS002G030082F02AtanSeries q11EdgeS002G030082F02AtanShifted
    q11EdgeS002G030082F02AtanIndex_exact q11EdgeS002G030082F02AtanRatio_exact q11EdgeS002G030082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F02AtanSeries.lo = N3.frac (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bbf662e7e34400ce
  have hBridge5 : q11EdgeS002G030082F02AtanSeries.hi = N3.frac (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9e84338eb2f03c5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G030082F02AtanSeries.lo) = N3.frac (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G030082F02AtanSeries.hi) = N3.frac (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G030082F02AtanShifted.lo = N3.frac (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dad8091bae4b8165
  have hBridge17 : q11EdgeS002G030082F02AtanShifted.hi = N3.frac (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e98ae64c0e97132
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G030082F02AtanSeries.lo) = q11EdgeS002G030082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G030082F02AtanSeries.hi) = q11EdgeS002G030082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G030082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9af136ea8143f145 : q11EdgeS002G030082F02AtanPositive.lo = N3.frac (50113237058923573390657131022787364094471570472621484960963779240607143158516967736583025539136343406432037895365775638921955639387204094359596619575645113002882345818861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c21491d06ae59e1e : q11EdgeS002G030082F02AtanPositive.hi = N3.frac (50113237058953337439464422298007041571300958722748218965027767200136367300492838911653727627363723787511654960223229213754008020583118460351967680598690263533013941527827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F02AtanPositive_exact : atanP q11EdgeS002G030082F02AtanMagnitude = q11EdgeS002G030082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082F02AtanMagnitude q11EdgeS002G030082F02AtanReduced q11EdgeS002G030082F02AtanShifted q11EdgeS002G030082F02AtanPositive
    q11EdgeS002G030082F02AtanReduced_exact q11EdgeS002G030082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F02AtanMagnitude = N3.frac (1538549910088668699581) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (1 : Int) * 60796600287500000000 < (1538549910088668699581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477753309801168699580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082F02AtanShifted.lo = N3.frac (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dad8091bae4b8165
  have hBridge24 : q11EdgeS002G030082F02AtanShifted.hi = N3.frac (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e98ae64c0e97132
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (67764699833238307267315394820459483988284744353465052378291427144688027075874521508510017255169916076760184071197000440733426336283161443193474218194883727 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50113237058923573390657131022787364094471570472621484960963779240607143158516967736583025539136343406432037895365775638921955639387204094359596619575645113002882345818861 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082F02AtanShifted.hi) = N3.frac (50113237058923573390657131022787364094471570472621484960963779240607143158516967736583025539136343406432037895365775638921955639387204094359596619575645113002882345818861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (67764699831677813913786584115396266104022681222666312484150790686391904581327776862469539065531606626651231159166268071639762274800315765553606919985310577 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50113237058953337439464422298007041571300958722748218965027767200136367300492838911653727627363723787511654960223229213754008020583118460351967680598690263533013941527827 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082F02AtanShifted.lo) = N3.frac (50113237058953337439464422298007041571300958722748218965027767200136367300492838911653727627363723787511654960223229213754008020583118460351967680598690263533013941527827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082F02AtanPositive.lo = N3.frac (50113237058923573390657131022787364094471570472621484960963779240607143158516967736583025539136343406432037895365775638921955639387204094359596619575645113002882345818861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9af136ea8143f145
  have hBridge46 : q11EdgeS002G030082F02AtanPositive.hi = N3.frac (50113237058953337439464422298007041571300958722748218965027767200136367300492838911653727627363723787511654960223229213754008020583118460351967680598690263533013941527827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c21491d06ae59e1e
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (50113237058923573390657131022787364094471570472621484960963779240607143158516967736583025539136343406432037895365775638921955639387204094359596619575645113002882345818861 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50113237058923573390657131022787364094471570472621484960963779240607143158516967736583025539136343406432037895365775638921955639387204094359596619575645113002882345818861 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082F02AtanShifted.hi) = q11EdgeS002G030082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (50113237058953337439464422298007041571300958722748218965027767200136367300492838911653727627363723787511654960223229213754008020583118460351967680598690263533013941527827 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50113237058953337439464422298007041571300958722748218965027767200136367300492838911653727627363723787511654960223229213754008020583118460351967680598690263533013941527827 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082F02AtanShifted.lo) = q11EdgeS002G030082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082F02AtanValue_exact : atanI q11EdgeS002G030082F02AtanArgument = q11EdgeS002G030082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082F02AtanArgument q11EdgeS002G030082F02AtanMagnitude q11EdgeS002G030082F02AtanPositive q11EdgeS002G030082F02AtanValue
    q11EdgeS002G030082F02AtanMagnitude_exact q11EdgeS002G030082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F02AtanArgument = N3.frac (1538549910088668699581) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (0 : Int) * 60796600287500000000 ≤ (1538549910088668699581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1538549910088668699581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082F02AtanPositive.lo = N3.frac (50113237058923573390657131022787364094471570472621484960963779240607143158516967736583025539136343406432037895365775638921955639387204094359596619575645113002882345818861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9af136ea8143f145
  have hBridge10 : q11EdgeS002G030082F02AtanPositive.hi = N3.frac (50113237058953337439464422298007041571300958722748218965027767200136367300492838911653727627363723787511654960223229213754008020583118460351967680598690263533013941527827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c21491d06ae59e1e
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1683683645132 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (50113237058923573390657131022787364094471570472621484960963779240607143158516967736583025539136343406432037895365775638921955639387204094359596619575645113002882345818861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11986961574929007118126697484906620805441034484467662313485704936511582985685368125958587370973756729221906038824923553060313946464612739190911257396231431109205752283136 rfl
  have hInt13 : (50113237058923573390657131022787364094471570472621484960963779240607143158516967736583025539136343406432037895365775638921955639387204094359596619575645113002882345818861 : Int) * 1099511627776 < ((1683683645132 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20738952827743602641892862594461100210982669564717763255201009302633114026709998822886605568661442302840791645507006356077246272176502213331989915646968568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS002G030082F02AtanPositive.lo) = N3.frac (1683683645132) 1099511627776 := root129_rdn_cert (1683683645132 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1683683645134 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (50113237058953337439464422298007041571300958722748218965027767200136367300492838911653727627363723787511654960223229213754008020583118460351967680598690263533013941527827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11986964925565538712257531939944098120150873538247837388841037683613930590955526091162763644515508933325353824433133111539411840798420689912611392080971564562749170122751 rfl
  have hInt17 : (50113237058953337439464422298007041571300958722748218965027767200136367300492838911653727627363723787511654960223229213754008020583118460351967680598690263533013941527827 : Int) * 1099511627776 ≤ (1683683645134 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20738949477107071047762028139423622896272830510937588179845676555530766421439840857682429295119690098737343859898796797598148377842694262610289780962228435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS002G030082F02AtanPositive.hi) = N3.frac (1683683645134) 1099511627776 := root129_rup_cert (1683683645134 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082F02AtanValue.lo = N3.frac (420920911283) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G030082F02AtanValue.hi = N3.frac (841841822567) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683683645132 : Int) * 274877906944 = (420920911283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082F02AtanPositive.lo) = q11EdgeS002G030082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683683645134 : Int) * 549755813888 = (841841822567 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082F02AtanPositive.hi) = q11EdgeS002G030082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082F02 : EV := ⟨⟨((3483159492493 : Rat) / 1099511627776), ((3483159492629 : Rat) / 1099511627776)⟩, ⟨((872781172035 : Rat) / 549755813888), ((3491124688195 : Rat) / 2199023255552)⟩, ⟨((420920911283 : Rat) / 274877906944), ((841841822567 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G030082F02AtU_exact : edge q11EdgeS002G030082F02U q11EdgeS002G030082Y = q11EdgeS002G030082F02 := by
  refine q11Edge082_exact q11EdgeS002G030082F02U q11EdgeS002G030082Y q11EdgeS002G030082F02LogArgument q11EdgeS002G030082F02AtanArgument q11EdgeS002G030082F02LogValue q11EdgeS002G030082F02AtanValue q11EdgeS002G030082F02
    q11EdgeS002G030082F02LogArgument_exact q11EdgeS002G030082F02AtanArgument_exact q11EdgeS002G030082F02LogValue_exact q11EdgeS002G030082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F02U = N3.frac (1538549910088668699581) (314755472843930845000) := rfl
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
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (1538549910088668699581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1538549910088668699581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082F02LogValue.lo = N3.frac (872781172035) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G030082F02LogValue.hi = N3.frac (3491124688195) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (872781172035 : Int) * (549755813888 : Int) = (872781172035 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.lo) = N3.frac (872781172035) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3491124688195 : Int) * (2199023255552 : Int) = (3491124688195 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.hi) = N3.frac (3491124688195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082F02AtanValue.lo = N3.frac (420920911283) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G030082F02AtanValue.hi = N3.frac (841841822567) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((872781172035 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323025358147 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.lo) - (1 : Rat)) = N3.frac (323025358147) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1538549910088668699581 : Int) * (323025358147 : Int) * (173038651149017483694162575360000 : Int) = (496990635733426855208581273836407 : Int) * 314755472843930845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.lo) - (1 : Rat))) = N3.frac (496990635733426855208581273836407) (173038651149017483694162575360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540745784840679636544258048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (420920911283 : Int) * (540745784840679636544258048 : Int) = (159941002474517498711640625 : Int) * 62951094568786169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082F02AtanValue.lo) = N3.frac (159941002474517498711640625) (540745784840679636544258048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540745784840679636544258048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((496990635733426855208581273836407 : Int) * 540745784840679636544258048 + (159941002474517498711640625 : Int) * 173038651149017483694162575360000) * (173038651149017483694162575360000 : Int) = (548171756525272454796306273836407 : Int) * 173038651149017483694162575360000 * 540745784840679636544258048 := rfl
  have hBridge57 : ((q11EdgeS002G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F02AtanValue.lo)) = N3.frac (548171756525272454796306273836407) (173038651149017483694162575360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3491124688195 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1292101432643 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.hi) - (1 : Rat)) = N3.frac (1292101432643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1538549910088668699581 : Int) * (1292101432643 : Int) * (692154604596069934776650301440000 : Int) = (1987962543018327665889201873822583 : Int) * 314755472843930845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.hi) - (1 : Rat))) = N3.frac (1987962543018327665889201873822583) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (841841822567 : Int) * (1081491569681359273088516096 : Int) = (319882004949414976175078125 : Int) * 62951094568786169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082F02AtanValue.hi) = N3.frac (319882004949414976175078125) (1081491569681359273088516096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1987962543018327665889201873822583 : Int) * 1081491569681359273088516096 + (319882004949414976175078125 : Int) * 692154604596069934776650301440000) * (692154604596069934776650301440000 : Int) = (2192687026185953250641251873822583 : Int) * 692154604596069934776650301440000 * 1081491569681359273088516096 := rfl
  have hBridge77 : ((q11EdgeS002G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F02AtanValue.hi)) = N3.frac (2192687026185953250641251873822583) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (173038651149017483694162575360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3483159492493 : Int) * 173038651149017483694162575360000 ≤ (548171756525272454796306273836407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46456635238870840537594128760832 rfl
  have hInt80 : (548171756525272454796306273836407 : Int) * 1099511627776 < ((3483159492493 : Int)+1) * 173038651149017483694162575360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126582015910146643156568446599167 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F02AtanValue.lo))) = N3.frac (3483159492493) 1099511627776 := root129_rdn_cert (3483159492493 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (692154604596069934776650301440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3483159492629 : Int)-1) * 692154604596069934776650301440000 < (2192687026185953250641251873822583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53284579359047135944739974545407 rfl
  have hInt84 : (2192687026185953250641251873822583 : Int) * 1099511627776 ≤ (3483159492629 : Int) * 692154604596069934776650301440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 638870025237022798831910326894592 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F02AtanValue.hi))) = N3.frac (3483159492629) 1099511627776 := root129_rup_cert (3483159492629 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082F02.g.lo = N3.frac (3483159492493) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3483159492493 : Int) * 1099511627776 = (3483159492493 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F02AtanValue.lo))) = q11EdgeS002G030082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082F02.g.hi = N3.frac (3483159492629) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3483159492629 : Int) * 1099511627776 = (3483159492629 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F02AtanValue.hi))) = q11EdgeS002G030082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082F02.l.lo = N3.frac (872781172035) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872781172035 : Int) * 549755813888 = (872781172035 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.lo) = q11EdgeS002G030082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082F02.l.hi = N3.frac (3491124688195) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3491124688195 : Int) * 2199023255552 = (3491124688195 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F02LogValue.hi) = q11EdgeS002G030082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082F02.a.lo = N3.frac (420920911283) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (420920911283 : Int) * 274877906944 = (420920911283 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G030082F02AtanValue.lo = q11EdgeS002G030082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082F02.a.hi = N3.frac (841841822567) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (841841822567 : Int) * 549755813888 = (841841822567 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G030082F02AtanValue.hi = q11EdgeS002G030082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082F02_exact : edge (q11EdgeS002G030082X + frequencyEdge 2) q11EdgeS002G030082Y = q11EdgeS002G030082F02 := by
  rw [q11EdgeS002G030082F02U_exact]
  exact q11EdgeS002G030082F02AtU_exact

end Li2Lean.P0.Q11Data
end
