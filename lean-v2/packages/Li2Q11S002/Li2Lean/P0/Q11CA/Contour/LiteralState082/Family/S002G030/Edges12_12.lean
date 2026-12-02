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
def q11EdgeS002G030082F03U : Rat := ((1853305382932599544581 : Rat) / 314755472843930845000)
def q11EdgeS002G030082F03LogArgument : Rat := ((3438437069013467480397830630436688606465561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082F03AtanArgument : Rat := ((1853305382932599544581 : Rat) / 60796600287500000000)
theorem q11EdgeS002G030082F03U_exact : q11EdgeS002G030082X + frequencyEdge 3 = q11EdgeS002G030082F03U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751661227978841587081 : Int) * 2 + (7 : Int) * 314755472843930845000) * (314755472843930845000 : Int) = (1853305382932599544581 : Int) * 314755472843930845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G030082X + frequencyEdge 3) = N3.frac (1853305382932599544581) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082F03U = N3.frac (1853305382932599544581) (314755472843930845000) := rfl
  have hInt9 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1853305382932599544581 : Int) * 314755472843930845000 = (1853305382932599544581 : Int) * 314755472843930845000 := rfl
  have hBridge12 : (q11EdgeS002G030082X + frequencyEdge 3) = q11EdgeS002G030082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G030082F03LogArgument_exact : q11EdgeS002G030082F03U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082F03LogArgument := by
  have hBridge1 : q11EdgeS002G030082F03U = N3.frac (1853305382932599544581) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853305382932599544581 : Int) * (1853305382932599544581 : Int) * (99071007685206487618886951142414025000000 : Int) = (3434740842406949435315174380436688606465561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082F03U * q11EdgeS002G030082F03U) = N3.frac (3434740842406949435315174380436688606465561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03U ^ 2) = (q11EdgeS002G030082F03U * q11EdgeS002G030082F03U) := pow_two q11EdgeS002G030082F03U
  have hBridge8 : (q11EdgeS002G030082F03U ^ 2) = N3.frac (3434740842406949435315174380436688606465561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3434740842406949435315174380436688606465561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (3438437069013467480397830630436688606465561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082F03U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (3438437069013467480397830630436688606465561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082F03LogArgument = N3.frac (3438437069013467480397830630436688606465561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3438437069013467480397830630436688606465561 : Int) * 99071007685206487618886951142414025000000 = (3438437069013467480397830630436688606465561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082F03U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082F03AtanArgument_exact : q11EdgeS002G030082F03U / q11EdgeS002G030082Y = q11EdgeS002G030082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G030082F03U = N3.frac (1853305382932599544581) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1853305382932599544581 : Int) * 62951094568786169 * (60796600287500000000 : Int) = (1853305382932599544581 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082F03U / q11EdgeS002G030082Y) = N3.frac (1853305382932599544581) (60796600287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082F03AtanArgument = N3.frac (1853305382932599544581) (60796600287500000000) := rfl
  have hInt10 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1853305382932599544581 : Int) * 60796600287500000000 = (1853305382932599544581 : Int) * 60796600287500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082F03U / q11EdgeS002G030082Y) = q11EdgeS002G030082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082F03LogK : Int := 5
def q11EdgeS002G030082F03LogDown : Rat := ((74532272891 : Rat) / 68719476736)
def q11EdgeS002G030082F03LogUp : Rat := ((1192516366257 : Rat) / 1099511627776)
def q11EdgeS002G030082F03LogY : Rat := ((5812796155 : Rat) / 143251749627)
theorem q11EdgeS002G030082F03LogK_exact : logRed q11EdgeS002G030082F03LogArgument = q11EdgeS002G030082F03LogK := by
  have hBridge1 : q11EdgeS002G030082F03LogArgument = N3.frac (3438437069013467480397830630436688606465561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (33465106399312492290723071151779335392041 : Int) * 3438437069013467480397830630436688606465561 + (-1161466558687865755783976927108490210328852 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082F03LogArgument.num = (3438437069013467480397830630436688606465561 : Int) ∧ q11EdgeS002G030082F03LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (33465106399312492290723071151779335392041) (-1161466558687865755783976927108490210328852) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3438437069013467480397830630436688606465561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3438437069013467480397830630436688606465561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3438437069013467480397830630436688606465561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99071007685206487618886951142414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99071007685206487618886951142414025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99071007685206487618886951142414025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3170272245926607603804382436557248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3438437069013467480397830630436688606465561 : Int) * 1 * (3170272245926607603804382436557248800000000 : Int) = (3438437069013467480397830630436688606465561 : Int) * 99071007685206487618886951142414025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082F03LogArgument / pow2z (5 : Int)) = N3.frac (3438437069013467480397830630436688606465561) (3170272245926607603804382436557248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3170272245926607603804382436557248800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3170272245926607603804382436557248799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3438437069013467480397830630436688606465561 : Int) * 3 ≤ (4 : Int) * 3170272245926607603804382436557248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2365777776666027974024037854918929380603317 rfl
  have hBridge42 : (q11EdgeS002G030082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3170272245926607603804382436557248800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3170272245926607603804382436557248799999999 rfl
  have hInt45 : (2 : Int) * 3170272245926607603804382436557248800000000 ≤ (3438437069013467480397830630436688606465561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3974766715187187233584727018195568219396683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G030082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G030082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3438437069013467480397830630436688606465561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G030082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G030082F03LogDown_exact : rdn (q11EdgeS002G030082F03LogArgument / pow2z q11EdgeS002G030082F03LogK) = q11EdgeS002G030082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G030082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F03LogArgument = N3.frac (3438437069013467480397830630436688606465561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3170272245926607603804382436557248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3438437069013467480397830630436688606465561 : Int) * 1 * (3170272245926607603804382436557248800000000 : Int) = (3438437069013467480397830630436688606465561 : Int) * 99071007685206487618886951142414025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F03LogArgument / pow2z q11EdgeS002G030082F03LogK) = N3.frac (3438437069013467480397830630436688606465561) (3170272245926607603804382436557248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3170272245926607603804382436557248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1192516366256 : Int) * 3170272245926607603804382436557248800000000 ≤ (3438437069013467480397830630436688606465561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1689982484278663839197985713665560395022336 rfl
  have hInt18 : (3438437069013467480397830630436688606465561 : Int) * 1099511627776 < ((1192516366256 : Int)+1) * 3170272245926607603804382436557248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1480289761647943764606396722891688404977663 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082F03LogArgument / pow2z q11EdgeS002G030082F03LogK)) = N3.frac (1192516366256) 1099511627776 := root129_rdn_cert (1192516366256 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082F03LogDown = N3.frac (74532272891) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192516366256 : Int) * 68719476736 = (74532272891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082F03LogArgument / pow2z q11EdgeS002G030082F03LogK)) = q11EdgeS002G030082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082F03LogUp_exact : rup (q11EdgeS002G030082F03LogArgument / pow2z q11EdgeS002G030082F03LogK) = q11EdgeS002G030082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G030082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F03LogArgument = N3.frac (3438437069013467480397830630436688606465561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3170272245926607603804382436557248800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3438437069013467480397830630436688606465561 : Int) * 1 * (3170272245926607603804382436557248800000000 : Int) = (3438437069013467480397830630436688606465561 : Int) * 99071007685206487618886951142414025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F03LogArgument / pow2z q11EdgeS002G030082F03LogK) = N3.frac (3438437069013467480397830630436688606465561) (3170272245926607603804382436557248800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3170272245926607603804382436557248800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1192516366257 : Int)-1) * 3170272245926607603804382436557248800000000 < (3438437069013467480397830630436688606465561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1689982484278663839197985713665560395022335 rfl
  have hInt18 : (3438437069013467480397830630436688606465561 : Int) * 1099511627776 ≤ (1192516366257 : Int) * 3170272245926607603804382436557248800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1480289761647943764606396722891688404977664 rfl
  have hBridge19 : (rup (q11EdgeS002G030082F03LogArgument / pow2z q11EdgeS002G030082F03LogK)) = N3.frac (1192516366257) 1099511627776 := root129_rup_cert (1192516366257 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082F03LogUp = N3.frac (1192516366257) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192516366257 : Int) * 1099511627776 = (1192516366257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082F03LogArgument / pow2z q11EdgeS002G030082F03LogK)) = q11EdgeS002G030082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082F03LogY_exact : logCoordinate q11EdgeS002G030082F03LogDown = q11EdgeS002G030082F03LogY := by
  have hBridge1 : q11EdgeS002G030082F03LogDown = N3.frac (74532272891) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((74532272891 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (5812796155 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082F03LogDown - (1 : Rat)) = N3.frac (5812796155) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((74532272891 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (143251749627 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082F03LogDown + (1 : Rat)) = N3.frac (143251749627) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5812796155 : Int) * 68719476736 * (143251749627 : Int) = (5812796155 : Int) * 68719476736 * (143251749627 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082F03LogDown - (1 : Rat)) / (q11EdgeS002G030082F03LogDown + (1 : Rat))) = N3.frac (5812796155) (143251749627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082F03LogDown = ((q11EdgeS002G030082F03LogDown - (1 : Rat)) / (q11EdgeS002G030082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082F03LogDown = N3.frac (5812796155) (143251749627) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt23 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5812796155 : Int) * 143251749627 = (5812796155 : Int) * 143251749627 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082F03LogDown = q11EdgeS002G030082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082F03LogH0 : Rat := ((13350862114696697607777632166305345415877349072715027732965749468961718184083664109593862417658150294850768202188 : Rat) / 13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713)
def q11EdgeS002G030082F03LogH1 : Rat := ((216959662507522958376642829875267950584627444961306749247049578558843509477954409618567539 : Rat) / 650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897)
def q11EdgeS002G030082F03LogH2 : Rat := ((31723578134649387650381371878701760262902381711793158162839023321568 : Rat) / 158431321498137703900432261570979941981232991401379288140844352300965)
def q11EdgeS002G030082F03LogH3 : Rat := ((220866422237282580004659004460921034864938731 : Rat) / 1544084880438912191992328825430593654305555017)
def q11EdgeS002G030082F03LogH4 : Rat := ((8371696254645180966172 : Rat) / 75243900494387880343473)
def q11EdgeS002G030082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082F03LogP1 : Rat := ((33788599139582784025 : Rat) / 20521063771196694639129)
def q11EdgeS002G030082F03LogP2 : Rat := ((1141669431815414452932015546169795200625 : Rat) / 421114058301521506906998770571980087537878641)
def q11EdgeS002G030082F03LogP3 : Rat := ((38575410781526278697959706800770249935003613842320920015625 : Rat) / 8641708445352965667296305176598905926249072258257052080409691943689)
def q11EdgeS002G030082F03LogP4 : Rat := ((1303409091541731270681041670608066828707850671991910514266208242655284000390625 : Rat) / 177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881)
def q11EdgeS002G030082F03LogP5 : Rat := ((44040367308991319391693104140526710410922237082109785781022651421520912810541970635937625009765625 : Rat) / 3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649)
def q11EdgeS002G030082F03LogP6 : Rat := ((1488062316963493863879448002119989601192749757981815245432852598810050790072378428342207030941315202218928750244140625 : Rat) / 74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721)
theorem q11EdgeS002G030082F03LogH6_exact : hsum (q11EdgeS002G030082F03LogY ^ 2) 6 0 = q11EdgeS002G030082F03LogH6 := by
  have hBridge1 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt2 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge6 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge8 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082F03LogH5_exact : hsum (q11EdgeS002G030082F03LogY ^ 2) 5 1 = q11EdgeS002G030082F03LogH5 := by
  have hBridge1 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt2 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge6 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge8 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788599139582784025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20521063771196694639129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH6)) = q11EdgeS002G030082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 5 0 q11EdgeS002G030082F03LogH6 q11EdgeS002G030082F03LogH5 q11EdgeS002G030082F03LogH6_exact hBridge32
theorem q11EdgeS002G030082F03LogH4_exact : hsum (q11EdgeS002G030082F03LogY ^ 2) 4 2 = q11EdgeS002G030082F03LogH4 := by
  have hBridge1 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt2 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge6 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge8 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F03LogH4 = N3.frac (8371696254645180966172) (75243900494387880343473) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (225731701483163641030419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788599139582784025 : Int) * (1 : Int) * (225731701483163641030419 : Int) = (33788599139582784025 : Int) * 20521063771196694639129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH5) = N3.frac (33788599139582784025) (225731701483163641030419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (225731701483163641030419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75243900494387880343473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 225731701483163641030419 + (33788599139582784025 : Int) * 9) * (75243900494387880343473 : Int) = (8371696254645180966172 : Int) * 9 * 225731701483163641030419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH5)) = N3.frac (8371696254645180966172) (75243900494387880343473) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75243900494387880343473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75243900494387880343473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8371696254645180966172 : Int) * 75243900494387880343473 = (8371696254645180966172 : Int) * 75243900494387880343473 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH5)) = q11EdgeS002G030082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 4 1 q11EdgeS002G030082F03LogH5 q11EdgeS002G030082F03LogH4 q11EdgeS002G030082F03LogH5_exact hBridge32
theorem q11EdgeS002G030082F03LogH3_exact : hsum (q11EdgeS002G030082F03LogY ^ 2) 3 3 = q11EdgeS002G030082F03LogH3 := by
  have hBridge1 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt2 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge6 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge8 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F03LogH3 = N3.frac (220866422237282580004659004460921034864938731) (1544084880438912191992328825430593654305555017) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F03LogH4 = N3.frac (8371696254645180966172) (75243900494387880343473) := rfl
  have hInt19 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75243900494387880343473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1544084880438912191992328825430593654305555017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788599139582784025 : Int) * (8371696254645180966172 : Int) * (1544084880438912191992328825430593654305555017 : Int) = (282867888866552577183457970836227107002300 : Int) * 20521063771196694639129 * 75243900494387880343473 := rfl
  have hBridge23 : ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH4) = N3.frac (282867888866552577183457970836227107002300) (1544084880438912191992328825430593654305555017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1544084880438912191992328825430593654305555017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1544084880438912191992328825430593654305555017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1544084880438912191992328825430593654305555017 + (282867888866552577183457970836227107002300 : Int) * 7) * (1544084880438912191992328825430593654305555017 : Int) = (220866422237282580004659004460921034864938731 : Int) * 7 * 1544084880438912191992328825430593654305555017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH4)) = N3.frac (220866422237282580004659004460921034864938731) (1544084880438912191992328825430593654305555017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1544084880438912191992328825430593654305555017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1544084880438912191992328825430593654305555017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (220866422237282580004659004460921034864938731 : Int) * 1544084880438912191992328825430593654305555017 = (220866422237282580004659004460921034864938731 : Int) * 1544084880438912191992328825430593654305555017 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH4)) = q11EdgeS002G030082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 3 2 q11EdgeS002G030082F03LogH4 q11EdgeS002G030082F03LogH3 q11EdgeS002G030082F03LogH4_exact hBridge32
theorem q11EdgeS002G030082F03LogH2_exact : hsum (q11EdgeS002G030082F03LogY ^ 2) 2 4 = q11EdgeS002G030082F03LogH2 := by
  have hBridge1 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt2 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge6 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge8 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F03LogH2 = N3.frac (31723578134649387650381371878701760262902381711793158162839023321568) (158431321498137703900432261570979941981232991401379288140844352300965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F03LogH3 = N3.frac (220866422237282580004659004460921034864938731) (1544084880438912191992328825430593654305555017) := rfl
  have hInt19 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1544084880438912191992328825430593654305555017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31686264299627540780086452314195988396246598280275857628168870460193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788599139582784025 : Int) * (220866422237282580004659004460921034864938731 : Int) * (31686264299627540780086452314195988396246598280275857628168870460193 : Int) = (7462767004369374058983912901154373331156686303460106934030572275 : Int) * 20521063771196694639129 * 1544084880438912191992328825430593654305555017 := rfl
  have hBridge23 : ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH3) = N3.frac (7462767004369374058983912901154373331156686303460106934030572275) (31686264299627540780086452314195988396246598280275857628168870460193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31686264299627540780086452314195988396246598280275857628168870460193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158431321498137703900432261570979941981232991401379288140844352300965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31686264299627540780086452314195988396246598280275857628168870460193 + (7462767004369374058983912901154373331156686303460106934030572275 : Int) * 5) * (158431321498137703900432261570979941981232991401379288140844352300965 : Int) = (31723578134649387650381371878701760262902381711793158162839023321568 : Int) * 5 * 31686264299627540780086452314195988396246598280275857628168870460193 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH3)) = N3.frac (31723578134649387650381371878701760262902381711793158162839023321568) (158431321498137703900432261570979941981232991401379288140844352300965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158431321498137703900432261570979941981232991401379288140844352300965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158431321498137703900432261570979941981232991401379288140844352300965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31723578134649387650381371878701760262902381711793158162839023321568 : Int) * 158431321498137703900432261570979941981232991401379288140844352300965 = (31723578134649387650381371878701760262902381711793158162839023321568 : Int) * 158431321498137703900432261570979941981232991401379288140844352300965 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH3)) = q11EdgeS002G030082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 2 3 q11EdgeS002G030082F03LogH3 q11EdgeS002G030082F03LogH2 q11EdgeS002G030082F03LogH3_exact hBridge32
theorem q11EdgeS002G030082F03LogH1_exact : hsum (q11EdgeS002G030082F03LogY ^ 2) 1 5 = q11EdgeS002G030082F03LogH1 := by
  have hBridge1 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt2 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge6 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge8 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F03LogH1 = N3.frac (216959662507522958376642829875267950584627444961306749247049578558843509477954409618567539) (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F03LogH2 = N3.frac (31723578134649387650381371878701760262902381711793158162839023321568) (158431321498137703900432261570979941981232991401379288140844352300965) := rfl
  have hInt19 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158431321498137703900432261570979941981232991401379288140844352300965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788599139582784025 : Int) * (31723578134649387650381371878701760262902381711793158162839023321568 : Int) * (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 : Int) = (214379052972980304036653243396203131589075890393748591648615730376066875273672853670240 : Int) * 20521063771196694639129 * 158431321498137703900432261570979941981232991401379288140844352300965 := rfl
  have hBridge23 : ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH2) = N3.frac (214379052972980304036653243396203131589075890393748591648615730376066875273672853670240) (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 + (214379052972980304036653243396203131589075890393748591648615730376066875273672853670240 : Int) * 3) * (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 : Int) = (216959662507522958376642829875267950584627444961306749247049578558843509477954409618567539 : Int) * 3 * 650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH2)) = N3.frac (216959662507522958376642829875267950584627444961306749247049578558843509477954409618567539) (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216959662507522958376642829875267950584627444961306749247049578558843509477954409618567539 : Int) * 650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 = (216959662507522958376642829875267950584627444961306749247049578558843509477954409618567539 : Int) * 650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH2)) = q11EdgeS002G030082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 1 4 q11EdgeS002G030082F03LogH2 q11EdgeS002G030082F03LogH1 q11EdgeS002G030082F03LogH2_exact hBridge32
theorem q11EdgeS002G030082F03LogH0_exact : hsum (q11EdgeS002G030082F03LogY ^ 2) 0 6 = q11EdgeS002G030082F03LogH0 := by
  have hBridge1 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt2 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge6 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge8 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082F03LogH0 = N3.frac (13350862114696697607777632166305345415877349072715027732965749468961718184083664109593862417658150294850768202188) (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082F03LogH1 = N3.frac (216959662507522958376642829875267950584627444961306749247049578558843509477954409618567539) (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897) := rfl
  have hInt19 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33788599139582784025 : Int) * (216959662507522958376642829875267950584627444961306749247049578558843509477954409618567539 : Int) * (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 : Int) = (7330763065925861437806542581696649526900136337650589401423764604969513937949625224117872386272756426112764475 : Int) * 20521063771196694639129 * 650235850363649934217818529895615242359115107212739001966202888485402327808042210294691897 := rfl
  have hBridge23 : ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH1) = N3.frac (7330763065925861437806542581696649526900136337650589401423764604969513937949625224117872386272756426112764475) (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 + (7330763065925861437806542581696649526900136337650589401423764604969513937949625224117872386272756426112764475 : Int) * 1) * (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 : Int) = (13350862114696697607777632166305345415877349072715027732965749468961718184083664109593862417658150294850768202188 : Int) * 1 * 13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH1)) = N3.frac (13350862114696697607777632166305345415877349072715027732965749468961718184083664109593862417658150294850768202188) (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13350862114696697607777632166305345415877349072715027732965749468961718184083664109593862417658150294850768202188 : Int) * 13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 = (13350862114696697607777632166305345415877349072715027732965749468961718184083664109593862417658150294850768202188 : Int) * 13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082F03LogY ^ 2) * q11EdgeS002G030082F03LogH1)) = q11EdgeS002G030082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 0 5 q11EdgeS002G030082F03LogH1 q11EdgeS002G030082F03LogH0 q11EdgeS002G030082F03LogH1_exact hBridge32
theorem q11EdgeS002G030082F03LogP0_exact : (q11EdgeS002G030082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082F03LogP0 := by
  have hBridge1 : q11EdgeS002G030082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082F03LogP1_exact : (q11EdgeS002G030082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082F03LogP1 := by
  have hBridge1 : q11EdgeS002G030082F03LogP1 = N3.frac (33788599139582784025) (20521063771196694639129) := rfl
  have hBridge2 : q11EdgeS002G030082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt4 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge8 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge10 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33788599139582784025 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 1 * 20521063771196694639129 := rfl
  have hBridge15 : (q11EdgeS002G030082F03LogP0 * (q11EdgeS002G030082F03LogY ^ 2)) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33788599139582784025 : Int) * 20521063771196694639129 = (33788599139582784025 : Int) * 20521063771196694639129 := rfl
  have hBridge19 : (q11EdgeS002G030082F03LogP0 * (q11EdgeS002G030082F03LogY ^ 2)) = q11EdgeS002G030082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 0 q11EdgeS002G030082F03LogP0 q11EdgeS002G030082F03LogP1 q11EdgeS002G030082F03LogP0_exact hBridge19
theorem q11EdgeS002G030082F03LogP2_exact : (q11EdgeS002G030082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082F03LogP2 := by
  have hBridge1 : q11EdgeS002G030082F03LogP2 = N3.frac (1141669431815414452932015546169795200625) (421114058301521506906998770571980087537878641) := rfl
  have hBridge2 : q11EdgeS002G030082F03LogP1 = N3.frac (33788599139582784025) (20521063771196694639129) := rfl
  have hBridge3 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt4 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge8 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge10 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge9.trans hBridge8
  have hInt11 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421114058301521506906998770571980087537878641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33788599139582784025 : Int) * (33788599139582784025 : Int) * (421114058301521506906998770571980087537878641 : Int) = (1141669431815414452932015546169795200625 : Int) * 20521063771196694639129 * 20521063771196694639129 := rfl
  have hBridge15 : (q11EdgeS002G030082F03LogP1 * (q11EdgeS002G030082F03LogY ^ 2)) = N3.frac (1141669431815414452932015546169795200625) (421114058301521506906998770571980087537878641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421114058301521506906998770571980087537878641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421114058301521506906998770571980087537878641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1141669431815414452932015546169795200625 : Int) * 421114058301521506906998770571980087537878641 = (1141669431815414452932015546169795200625 : Int) * 421114058301521506906998770571980087537878641 := rfl
  have hBridge19 : (q11EdgeS002G030082F03LogP1 * (q11EdgeS002G030082F03LogY ^ 2)) = q11EdgeS002G030082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 1 q11EdgeS002G030082F03LogP1 q11EdgeS002G030082F03LogP2 q11EdgeS002G030082F03LogP1_exact hBridge19
theorem q11EdgeS002G030082F03LogP3_exact : (q11EdgeS002G030082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082F03LogP3 := by
  have hBridge1 : q11EdgeS002G030082F03LogP3 = N3.frac (38575410781526278697959706800770249935003613842320920015625) (8641708445352965667296305176598905926249072258257052080409691943689) := rfl
  have hBridge2 : q11EdgeS002G030082F03LogP2 = N3.frac (1141669431815414452932015546169795200625) (421114058301521506906998770571980087537878641) := rfl
  have hBridge3 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt4 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge8 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge10 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge9.trans hBridge8
  have hInt11 : (421114058301521506906998770571980087537878641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8641708445352965667296305176598905926249072258257052080409691943689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1141669431815414452932015546169795200625 : Int) * (33788599139582784025 : Int) * (8641708445352965667296305176598905926249072258257052080409691943689 : Int) = (38575410781526278697959706800770249935003613842320920015625 : Int) * 421114058301521506906998770571980087537878641 * 20521063771196694639129 := rfl
  have hBridge15 : (q11EdgeS002G030082F03LogP2 * (q11EdgeS002G030082F03LogY ^ 2)) = N3.frac (38575410781526278697959706800770249935003613842320920015625) (8641708445352965667296305176598905926249072258257052080409691943689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8641708445352965667296305176598905926249072258257052080409691943689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8641708445352965667296305176598905926249072258257052080409691943689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38575410781526278697959706800770249935003613842320920015625 : Int) * 8641708445352965667296305176598905926249072258257052080409691943689 = (38575410781526278697959706800770249935003613842320920015625 : Int) * 8641708445352965667296305176598905926249072258257052080409691943689 := rfl
  have hBridge19 : (q11EdgeS002G030082F03LogP2 * (q11EdgeS002G030082F03LogY ^ 2)) = q11EdgeS002G030082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 2 q11EdgeS002G030082F03LogP2 q11EdgeS002G030082F03LogP3 q11EdgeS002G030082F03LogP2_exact hBridge19
theorem q11EdgeS002G030082F03LogP4_exact : (q11EdgeS002G030082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082F03LogP4 := by
  have hBridge1 : q11EdgeS002G030082F03LogP4 = N3.frac (1303409091541731270681041670608066828707850671991910514266208242655284000390625) (177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881) := rfl
  have hBridge2 : q11EdgeS002G030082F03LogP3 = N3.frac (38575410781526278697959706800770249935003613842320920015625) (8641708445352965667296305176598905926249072258257052080409691943689) := rfl
  have hBridge3 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt4 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge8 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge10 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge9.trans hBridge8
  have hInt11 : (8641708445352965667296305176598905926249072258257052080409691943689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38575410781526278697959706800770249935003613842320920015625 : Int) * (33788599139582784025 : Int) * (177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881 : Int) = (1303409091541731270681041670608066828707850671991910514266208242655284000390625 : Int) * 8641708445352965667296305176598905926249072258257052080409691943689 * 20521063771196694639129 := rfl
  have hBridge15 : (q11EdgeS002G030082F03LogP3 * (q11EdgeS002G030082F03LogY ^ 2)) = N3.frac (1303409091541731270681041670608066828707850671991910514266208242655284000390625) (177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1303409091541731270681041670608066828707850671991910514266208242655284000390625 : Int) * 177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881 = (1303409091541731270681041670608066828707850671991910514266208242655284000390625 : Int) * 177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881 := rfl
  have hBridge19 : (q11EdgeS002G030082F03LogP3 * (q11EdgeS002G030082F03LogY ^ 2)) = q11EdgeS002G030082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 3 q11EdgeS002G030082F03LogP3 q11EdgeS002G030082F03LogP4 q11EdgeS002G030082F03LogP3_exact hBridge19
theorem q11EdgeS002G030082F03LogP5_exact : (q11EdgeS002G030082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082F03LogP5 := by
  have hBridge1 : q11EdgeS002G030082F03LogP5 = N3.frac (44040367308991319391693104140526710410922237082109785781022651421520912810541970635937625009765625) (3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649) := rfl
  have hBridge2 : q11EdgeS002G030082F03LogP4 = N3.frac (1303409091541731270681041670608066828707850671991910514266208242655284000390625) (177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881) := rfl
  have hBridge3 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt4 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge8 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge10 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge9.trans hBridge8
  have hInt11 : (177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1303409091541731270681041670608066828707850671991910514266208242655284000390625 : Int) * (33788599139582784025 : Int) * (3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649 : Int) = (44040367308991319391693104140526710410922237082109785781022651421520912810541970635937625009765625 : Int) * 177337050099177254786677780880622338825213211058019727808964424132382453038556966444006881 * 20521063771196694639129 := rfl
  have hBridge15 : (q11EdgeS002G030082F03LogP4 * (q11EdgeS002G030082F03LogY ^ 2)) = N3.frac (44040367308991319391693104140526710410922237082109785781022651421520912810541970635937625009765625) (3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44040367308991319391693104140526710410922237082109785781022651421520912810541970635937625009765625 : Int) * 3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649 = (44040367308991319391693104140526710410922237082109785781022651421520912810541970635937625009765625 : Int) * 3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649 := rfl
  have hBridge19 : (q11EdgeS002G030082F03LogP4 * (q11EdgeS002G030082F03LogY ^ 2)) = q11EdgeS002G030082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 4 q11EdgeS002G030082F03LogP4 q11EdgeS002G030082F03LogP5 q11EdgeS002G030082F03LogP4_exact hBridge19
theorem q11EdgeS002G030082F03LogP6_exact : (q11EdgeS002G030082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082F03LogP6 := by
  have hBridge1 : q11EdgeS002G030082F03LogP6 = N3.frac (1488062316963493863879448002119989601192749757981815245432852598810050790072378428342207030941315202218928750244140625) (74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721) := rfl
  have hBridge2 : q11EdgeS002G030082F03LogP5 = N3.frac (44040367308991319391693104140526710410922237082109785781022651421520912810541970635937625009765625) (3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649) := rfl
  have hBridge3 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hInt4 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge8 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge10 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge9.trans hBridge8
  have hInt11 : (3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44040367308991319391693104140526710410922237082109785781022651421520912810541970635937625009765625 : Int) * (33788599139582784025 : Int) * (74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721 : Int) = (1488062316963493863879448002119989601192749757981815245432852598810050790072378428342207030941315202218928750244140625 : Int) * 3639144914081119567183588806470086027186486073557466493699361555733658728221558495737203057801421146843087846649 * 20521063771196694639129 := rfl
  have hBridge15 : (q11EdgeS002G030082F03LogP5 * (q11EdgeS002G030082F03LogY ^ 2)) = N3.frac (1488062316963493863879448002119989601192749757981815245432852598810050790072378428342207030941315202218928750244140625) (74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1488062316963493863879448002119989601192749757981815245432852598810050790072378428342207030941315202218928750244140625 : Int) * 74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721 = (1488062316963493863879448002119989601192749757981815245432852598810050790072378428342207030941315202218928750244140625 : Int) * 74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721 := rfl
  have hBridge19 : (q11EdgeS002G030082F03LogP5 * (q11EdgeS002G030082F03LogY ^ 2)) = q11EdgeS002G030082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03LogY ^ 2) 5 q11EdgeS002G030082F03LogP5 q11EdgeS002G030082F03LogP6 q11EdgeS002G030082F03LogP5_exact hBridge19
def q11EdgeS002G030082F03LogPositive : QI := ⟨((3899896786013 : Rat) / 1099511627776), ((3899896786015 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082F03LogPositive_exact : logPos q11EdgeS002G030082F03LogArgument q11EdgeS002G030082F03LogK = q11EdgeS002G030082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082F03LogArgument q11EdgeS002G030082F03LogK q11EdgeS002G030082F03LogDown q11EdgeS002G030082F03LogUp q11EdgeS002G030082F03LogY q11EdgeS002G030082F03LogH0 q11EdgeS002G030082F03LogP6 q11EdgeS002G030082F03LogPositive
    q11EdgeS002G030082F03LogDown_exact q11EdgeS002G030082F03LogUp_exact q11EdgeS002G030082F03LogY_exact q11EdgeS002G030082F03LogH0_exact q11EdgeS002G030082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F03LogDown = N3.frac (74532272891) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G030082F03LogUp = N3.frac (1192516366257) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082F03LogY = N3.frac (5812796155) (143251749627) := rfl
  have hBridge7 : q11EdgeS002G030082F03LogH0 = N3.frac (13350862114696697607777632166305345415877349072715027732965749468961718184083664109593862417658150294850768202188) (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713) := rfl
  have hBridge8 : q11EdgeS002G030082F03LogP6 = N3.frac (1488062316963493863879448002119989601192749757981815245432852598810050790072378428342207030941315202218928750244140625) (74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (74532272891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74532272890 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (143251749627 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143251749626 rfl
  have hInt15 : (0 : Int) * 143251749627 ≤ (5812796155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5812796155 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G030082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5812796155 : Int) * (13350862114696697607777632166305345415877349072715027732965749468961718184083664109593862417658150294850768202188 : Int) * (1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051 : Int) = (77605839966244132845687518351304032389358730641470728616901675259873967302635104934558702072962300138320661704474668987140 : Int) * 143251749627 * 13343531351630771746339825623723648766350448936377377143564325704356748670145714484369744545271877538424655437713 := rfl
  have hBridge21 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogH0) = N3.frac (77605839966244132845687518351304032389358730641470728616901675259873967302635104934558702072962300138320661704474668987140) (1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (77605839966244132845687518351304032389358730641470728616901675259873967302635104934558702072962300138320661704474668987140 : Int) * (1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051 : Int) = (155211679932488265691375036702608064778717461282941457233803350519747934605270209869117404145924600276641323408949337974280 : Int) * 1 * 1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogH0)) = N3.frac (155211679932488265691375036702608064778717461282941457233803350519747934605270209869117404145924600276641323408949337974280) (1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10697915296018125194849802198179667836712713713404279847975137319837248795819158124771258171058847998813155050975688381004485666579897219907337067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5812796155 : Int) * (1488062316963493863879448002119989601192749757981815245432852598810050790072378428342207030941315202218928750244140625 : Int) * (10697915296018125194849802198179667836712713713404279847975137319837248795819158124771258171058847998813155050975688381004485666579897219907337067 : Int) = (8649802914445788407324548730245507402453199207073876218572466897044820807887433499972524053669643038101236507638095936279296875 : Int) * 143251749627 * 74679124854484770800863666286113889438929677816327197911824338208417886326408087332416356142596155649069006892260848134963670746928721 := rfl
  have hBridge31 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) = N3.frac (8649802914445788407324548730245507402453199207073876218572466897044820807887433499972524053669643038101236507638095936279296875) (10697915296018125194849802198179667836712713713404279847975137319837248795819158124771258171058847998813155050975688381004485666579897219907337067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (143251749627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5812796155 : Int) * (5812796155 : Int) * (20521063771196694639129 : Int) = (33788599139582784025 : Int) * 143251749627 * 143251749627 := rfl
  have hBridge36 : (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) = N3.frac (33788599139582784025) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G030082F03LogY ^ 2) = (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogY) := pow_two q11EdgeS002G030082F03LogY
  have hBridge38 : (q11EdgeS002G030082F03LogY ^ 2) = N3.frac (33788599139582784025) (20521063771196694639129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 20521063771196694639129 - (33788599139582784025 : Int) * 1) * (20521063771196694639129 : Int) = (20487275172057111855104 : Int) * 1 * 20521063771196694639129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2)) = N3.frac (20487275172057111855104) (20521063771196694639129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10697915296018125194849802198179667836712713713404279847975137319837248795819158124771258171058847998813155050975688381004485666579897219907337067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (20521063771196694639129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10680300830433074854514269644236602264989994116529433051177518037611822507836786246907966957444459332558366322691347585639298264465529583007956992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20487275172057111855104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8649802914445788407324548730245507402453199207073876218572466897044820807887433499972524053669643038101236507638095936279296875 : Int) * 20521063771196694639129 * (10680300830433074854514269644236602264989994116529433051177518037611822507836786246907966957444459332558366322691347585639298264465529583007956992 : Int) = (8649802914445788407324548730245507402453199207073876218572466897044820807887433499972524053669643038101236507638095936279296875 : Int) * 10697915296018125194849802198179667836712713713404279847975137319837248795819158124771258171058847998813155050975688381004485666579897219907337067 * (20487275172057111855104 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) / ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2))) = N3.frac (8649802914445788407324548730245507402453199207073876218572466897044820807887433499972524053669643038101236507638095936279296875) (10680300830433074854514269644236602264989994116529433051177518037611822507836786246907966957444459332558366322691347585639298264465529583007956992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10680300830433074854514269644236602264989994116529433051177518037611822507836786246907966957444459332558366322691347585639298264465529583007956992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5340150415216537427257134822118301132494997058264716525588759018805911253918393123453983478722229666279183161345673792819649132232764791503978496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8649802914445788407324548730245507402453199207073876218572466897044820807887433499972524053669643038101236507638095936279296875 : Int) * (5340150415216537427257134822118301132494997058264716525588759018805911253918393123453983478722229666279183161345673792819649132232764791503978496 : Int) = (8649802914445788407324548730245507402453199207073876218572466897044820807887433499972524053669643038101236507638095936279296875 : Int) * 1 * 10680300830433074854514269644236602264989994116529433051177518037611822507836786246907966957444459332558366322691347585639298264465529583007956992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) / ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2)))) = N3.frac (8649802914445788407324548730245507402453199207073876218572466897044820807887433499972524053669643038101236507638095936279296875) (5340150415216537427257134822118301132494997058264716525588759018805911253918393123453983478722229666279183161345673792819649132232764791503978496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G030082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G030082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G030082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G030082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1192516366257 : Int) * 68719476736 - (74532272891 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G030082F03LogUp - q11EdgeS002G030082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1192516366256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (74532272891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1192516366256 : Int) = (1 : Int) * 1099511627776 * (74532272891 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G030082F03LogUp - q11EdgeS002G030082F03LogDown) / q11EdgeS002G030082F03LogDown) = N3.frac (1) (1192516366256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5340150415216537427257134822118301132494997058264716525588759018805911253918393123453983478722229666279183161345673792819649132232764791503978496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((155211679932488265691375036702608064778717461282941457233803350519747934605270209869117404145924600276641323408949337974280 : Int) * 5340150415216537427257134822118301132494997058264716525588759018805911253918393123453983478722229666279183161345673792819649132232764791503978496 - (8649802914445788407324548730245507402453199207073876218572466897044820807887433499972524053669643038101236507638095936279296875 : Int) * 1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051) * (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 : Int) = (4769796595041212768134667788561743047429965895718551185095826619216506714616682469708837847997286948634642566536674828983319620736080407285822055 : Int) * 1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051 * 5340150415216537427257134822118301132494997058264716525588759018805911253918393123453983478722229666279183161345673792819649132232764791503978496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) / ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2))))) = N3.frac (4769796595041212768134667788561743047429965895718551185095826619216506714616682469708837847997286948634642566536674828983319620736080407285822055) (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G030082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4769796595041212768134667788561743047429965895718551185095826619216506714616682469708837847997286948634642566536674828983319620736080407285822055 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456) * (5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000 : Int) = (19870076925189613615880608027088119312846152171029688250199713328093304043507907086617584782147474430778421694416586989241058073459574955517817935370597900877751 : Int) * 58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) / ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2))))) + ((q11EdgeS002G030082F03LogK : Rat) * L2.lo)) = N3.frac (19870076925189613615880608027088119312846152171029688250199713328093304043507907086617584782147474430778421694416586989241058073459574955517817935370597900877751) (5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5340150415216537427257134822118301132494997058264716525588759018805911253918393123453983478722229666279183161345673792819649132232764791503978496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((155211679932488265691375036702608064778717461282941457233803350519747934605270209869117404145924600276641323408949337974280 : Int) * 5340150415216537427257134822118301132494997058264716525588759018805911253918393123453983478722229666279183161345673792819649132232764791503978496 + (8649802914445788407324548730245507402453199207073876218572466897044820807887433499972524053669643038101236507638095936279296875 : Int) * 1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051) * (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 : Int) = (4769796595041212958430331906369088008570037961119714039066209174841783523210954204694895621520823948030171747268821667210522788774191005430353305 : Int) * 1911484212323836212355458253908499244516121933572980482956829220169593383583479100921962050493235967778613812767006769483051 * 5340150415216537427257134822118301132494997058264716525588759018805911253918393123453983478722229666279183161345673792819649132232764791503978496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) / ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2))))) = N3.frac (4769796595041212958430331906369088008570037961119714039066209174841783523210954204694895621520823948030171747268821667210522788774191005430353305) (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1192516366256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4769796595041212958430331906369088008570037961119714039066209174841783523210954204694895621520823948030171747268821667210522788774191005430353305 : Int) * 1192516366256 + (1 : Int) * 58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456) * (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 : Int) = (4769796595090471531502839086529051234535819571709538745362874588463058724493867727631549777666979810760301042173742003774811756830632894658153881 : Int) * 58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 * 1192516366256 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) / ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2))))) + ((q11EdgeS002G030082F03LogUp - q11EdgeS002G030082F03LogDown) / q11EdgeS002G030082F03LogDown)) = N3.frac (4769796595090471531502839086529051234535819571709538745362874588463058724493867727631549777666979810760301042173742003774811756830632894658153881) (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G030082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4769796595090471531502839086529051234535819571709538745362874588463058724493867727631549777666979810760301042173742003774811756830632894658153881 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456) * (5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000 : Int) = (19870076925194311297656834029857991763255564182291389273545114406074405214885524636891197476757612797851063788739439105486027175362399790911476814485969801773129 : Int) * 58741654567381911699828483043301312457444967640911881781476349206865023793102324357993818265944526329071014774802411721016140454560412706543763456 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) / ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2))))) + ((q11EdgeS002G030082F03LogUp - q11EdgeS002G030082F03LogDown) / q11EdgeS002G030082F03LogDown)) + ((q11EdgeS002G030082F03LogK : Rat) * L2.hi)) = N3.frac (19870076925194311297656834029857991763255564182291389273545114406074405214885524636891197476757612797851063788739439105486027175362399790911476814485969801773129) (5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3899896786013 : Int) * 5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000 ≤ (19870076925189613615880608027088119312846152171029688250199713328093304043507907086617584782147474430778421694416586989241058073459574955517817935370597900877751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1471492701871755636285839828827627661700591549149136016874487656099485996967715736315585856480314444894943905767225973550824676873883522600863804464701192011776 rfl
  have hInt114 : (19870076925189613615880608027088119312846152171029688250199713328093304043507907086617584782147474430778421694416586989241058073459574955517817935370597900877751 : Int) * 1099511627776 < ((3899896786013 : Int)+1) * 5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4130548024540246135624682922341702215909135131693443040959789421276405096582234325291185447263479646241131569429842404994568356588680250224736195535298807988223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) / ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2))))) + ((q11EdgeS002G030082F03LogK : Rat) * L2.lo))) = N3.frac (3899896786013) 1099511627776 := root129_rdn_cert (3899896786013 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3899896786015 : Int)-1) * 5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000 < (19870076925194311297656834029857991763255564182291389273545114406074405214885524636891197476757612797851063788739439105486027175362399790911476814485969801773129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034607712011657147935659759208735917489800573453473293625871285068207977543173705679632245367829519735727238002507599005185379692451674393433461553117846831103 rfl
  have hInt118 : (19870076925194311297656834029857991763255564182291389273545114406074405214885524636891197476757612797851063788739439105486027175362399790911476814485969801773129 : Int) * 1099511627776 ≤ (3899896786015 : Int) * 5602040726412001771910522751169329877609726680842579057834277077375891093549950061606771303743794091136075475197068378545393033462563772825600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4567433014400344623974862991960593960119926107389105764208405792307683116006776355927139058375964571400348237194560779540207653770112098432166538446882153168896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) / ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2))))) + ((q11EdgeS002G030082F03LogUp - q11EdgeS002G030082F03LogDown) / q11EdgeS002G030082F03LogDown)) + ((q11EdgeS002G030082F03LogK : Rat) * L2.hi))) = N3.frac (3899896786015) 1099511627776 := root129_rup_cert (3899896786015 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G030082F03LogPositive.lo = N3.frac (3899896786013) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G030082F03LogPositive.hi = N3.frac (3899896786015) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3899896786013 : Int) * 1099511627776 = (3899896786013 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) / ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2))))) + ((q11EdgeS002G030082F03LogK : Rat) * L2.lo))) = q11EdgeS002G030082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3899896786015 : Int) * 1099511627776 = (3899896786015 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G030082F03LogY * q11EdgeS002G030082F03LogP6) / ((1 : Rat) - (q11EdgeS002G030082F03LogY ^ 2))))) + ((q11EdgeS002G030082F03LogUp - q11EdgeS002G030082F03LogDown) / q11EdgeS002G030082F03LogDown)) + ((q11EdgeS002G030082F03LogK : Rat) * L2.hi))) = q11EdgeS002G030082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G030082F03LogValue : QI := ⟨((3899896786013 : Rat) / 1099511627776), ((3899896786015 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G030082F03LogValue_exact : logI q11EdgeS002G030082F03LogArgument = q11EdgeS002G030082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082F03LogArgument q11EdgeS002G030082F03LogK q11EdgeS002G030082F03LogPositive q11EdgeS002G030082F03LogValue q11EdgeS002G030082F03LogK_exact q11EdgeS002G030082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F03LogArgument = N3.frac (3438437069013467480397830630436688606465561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (3438437069013467480397830630436688606465561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3438437069013467480397830630436688606465560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082F03LogPositive.lo = N3.frac (3899896786013) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G030082F03LogPositive.hi = N3.frac (3899896786015) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G030082F03LogValue.lo = N3.frac (3899896786013) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G030082F03LogValue.hi = N3.frac (3899896786015) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3899896786013 : Int) * 1099511627776 = (3899896786013 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G030082F03LogPositive.lo = q11EdgeS002G030082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3899896786015 : Int) * 1099511627776 = (3899896786015 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G030082F03LogPositive.hi = q11EdgeS002G030082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082F03AtanMagnitude : Rat := ((1853305382932599544581 : Rat) / 60796600287500000000)
def q11EdgeS002G030082F03AtanReduced : Rat := ((60796600287500000000 : Rat) / 1853305382932599544581)
def q11EdgeS002G030082F03AtanRatio : Rat := ((60796600287500000000 : Rat) / 1853305382932599544581)
def q11EdgeS002G030082F03AtanDown : Rat := ((9017209139 : Rat) / 274877906944)
def q11EdgeS002G030082F03AtanUp : Rat := ((36068836557 : Rat) / 1099511627776)
def q11EdgeS002G030082F03AtanIndex : Nat := 0
theorem q11EdgeS002G030082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082F03AtanArgument = q11EdgeS002G030082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082F03AtanArgument = N3.frac (1853305382932599544581) (60796600287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (0 : Int) * 60796600287500000000 ≤ (1853305382932599544581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1853305382932599544581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082F03AtanMagnitude = N3.frac (1853305382932599544581) (60796600287500000000) := rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1853305382932599544581 : Int) * 60796600287500000000 = (1853305382932599544581 : Int) * 60796600287500000000 := rfl
  have hBridge11 : q11EdgeS002G030082F03AtanArgument = q11EdgeS002G030082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082F03AtanMagnitude = q11EdgeS002G030082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G030082F03AtanMagnitude = N3.frac (1853305382932599544581) (60796600287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (1 : Int) * 60796600287500000000 < (1853305382932599544581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1792508782645099544580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1853305382932599544581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1853305382932599544581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60796600287500000000 * (1853305382932599544581 : Int) = (60796600287500000000 : Int) * 1 * (1853305382932599544581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082F03AtanMagnitude) = N3.frac (60796600287500000000) (1853305382932599544581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082F03AtanReduced = N3.frac (60796600287500000000) (1853305382932599544581) := rfl
  have hInt14 : (1853305382932599544581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1853305382932599544581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60796600287500000000 : Int) * 1853305382932599544581 = (60796600287500000000 : Int) * 1853305382932599544581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082F03AtanMagnitude) = q11EdgeS002G030082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082F03AtanIndex_exact : atIdx q11EdgeS002G030082F03AtanReduced = q11EdgeS002G030082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G030082F03AtanReduced = N3.frac (60796600287500000000) (1853305382932599544581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1853305382932599544581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853305382932599544580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60796600287500000000 : Int) * 8 < (1 : Int) * 1853305382932599544581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1366932580632599544580 rfl
  have hBridge13 : q11EdgeS002G030082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G030082F03AtanIndex]
theorem q11EdgeS002G030082F03AtanRatio_exact : (q11EdgeS002G030082F03AtanReduced - (q11EdgeS002G030082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082F03AtanReduced * ((q11EdgeS002G030082F03AtanIndex : Rat) / 4)) = q11EdgeS002G030082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G030082F03AtanReduced = N3.frac (60796600287500000000) (1853305382932599544581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G030082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G030082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1853305382932599544581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1853305382932599544581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60796600287500000000 : Int) * 1 - (0 : Int) * 1853305382932599544581) * (1853305382932599544581 : Int) = (60796600287500000000 : Int) * 1853305382932599544581 * 1 := rfl
  have hBridge16 : (q11EdgeS002G030082F03AtanReduced - ((q11EdgeS002G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (60796600287500000000) (1853305382932599544581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1853305382932599544581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60796600287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1853305382932599544581 * 1 := rfl
  have hBridge22 : (q11EdgeS002G030082F03AtanReduced * ((q11EdgeS002G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082F03AtanReduced * ((q11EdgeS002G030082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853305382932599544581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1853305382932599544581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60796600287500000000 : Int) * 1 * (1853305382932599544581 : Int) = (60796600287500000000 : Int) * 1853305382932599544581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082F03AtanReduced - ((q11EdgeS002G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082F03AtanReduced * ((q11EdgeS002G030082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60796600287500000000) (1853305382932599544581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082F03AtanRatio = N3.frac (60796600287500000000) (1853305382932599544581) := rfl
  have hInt35 : (1853305382932599544581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1853305382932599544581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60796600287500000000 : Int) * 1853305382932599544581 = (60796600287500000000 : Int) * 1853305382932599544581 := rfl
  have hBridge38 : ((q11EdgeS002G030082F03AtanReduced - ((q11EdgeS002G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082F03AtanReduced * ((q11EdgeS002G030082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082F03AtanDown_exact : rdn q11EdgeS002G030082F03AtanRatio = q11EdgeS002G030082F03AtanDown := by
  have hBridge1 : q11EdgeS002G030082F03AtanRatio = N3.frac (60796600287500000000) (1853305382932599544581) := rfl
  have hInt2 : 0 < (1853305382932599544581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36068836556 : Int) * 1853305382932599544581 ≤ (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5029647907875496964 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 < ((36068836556 : Int)+1) * 1853305382932599544581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1848275735024724047616 rfl
  have hBridge5 : (rdn q11EdgeS002G030082F03AtanRatio) = N3.frac (36068836556) 1099511627776 := root129_rdn_cert (36068836556 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36068836556 : Int) * 274877906944 = (9017209139 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082F03AtanRatio) = q11EdgeS002G030082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082F03AtanUp_exact : rup q11EdgeS002G030082F03AtanRatio = q11EdgeS002G030082F03AtanUp := by
  have hBridge1 : q11EdgeS002G030082F03AtanRatio = N3.frac (60796600287500000000) (1853305382932599544581) := rfl
  have hInt2 : 0 < (1853305382932599544581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36068836557 : Int)-1) * 1853305382932599544581 < (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5029647907875496963 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 ≤ (36068836557 : Int) * 1853305382932599544581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848275735024724047617 rfl
  have hBridge5 : (rup q11EdgeS002G030082F03AtanRatio) = N3.frac (36068836557) 1099511627776 := root129_rup_cert (36068836557 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082F03AtanUp = N3.frac (36068836557) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36068836557 : Int) * 1099511627776 = (36068836557 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082F03AtanRatio) = q11EdgeS002G030082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082F03AtanH0 : Rat := ((8529938071257633525199056699102764476005526700066266070904071946806585270018602275086989045202145390211315856229799213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G030082F03AtanH1 : Rat := ((37620137340318912406383484244133906897600106552675652331772899506392420615340297782694546821787 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G030082F03AtanH2 : Rat := ((298702302597031960672141162289756886462095313223418574772900516982631133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G030082F03AtanH3 : Rat := ((564717444509933561763963499846461111283720224175 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G030082F03AtanH4 : Rat := ((830404710439149371518607 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G030082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082F03AtanP1 : Rat := ((81310060656465121321 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G030082F03AtanP2 : Rat := ((6611325963958037235982034030995248785041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G030082F03AtanP3 : Rat := ((537567315149090746162323533454247015160257480506517914959161 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G030082F03AtanP4 : Rat := ((43709631001705670273455394126864965605797114365314355254713354034585586625371681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G030082F03AtanP5 : Rat := ((3554032748020396370705730097776556516679580228664667087359858235941691937037220858393435544382710601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G030082F03AtanP6 : Rat := ((288978618316601849233881682671862875991376035239211595646958916085678170344836490358368431817809287723135854740297823921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G030082F03AtanH6_exact : hsum (-q11EdgeS002G030082F03AtanDown ^ 2) 6 0 = q11EdgeS002G030082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge8 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (-81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082F03AtanH5_exact : hsum (-q11EdgeS002G030082F03AtanDown ^ 2) 5 1 = q11EdgeS002G030082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge8 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (-81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-81310060656465121321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH6)) = q11EdgeS002G030082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F03AtanDown ^ 2) 5 0 q11EdgeS002G030082F03AtanH6 q11EdgeS002G030082F03AtanH5 q11EdgeS002G030082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_febb5e9b302ed22a : q11EdgeS002G030082F03AtanH4 = N3.frac (830404710439149371518607) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanH4_exact : hsum (-q11EdgeS002G030082F03AtanDown ^ 2) 4 2 = q11EdgeS002G030082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge8 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (-81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F03AtanH4 = N3.frac (830404710439149371518607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_febb5e9b302ed22a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-81310060656465121321 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-81310060656465121321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH5) = N3.frac (-81310060656465121321) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-81310060656465121321 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830404710439149371518607 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH5)) = N3.frac (830404710439149371518607) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830404710439149371518607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830404710439149371518607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH5)) = q11EdgeS002G030082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F03AtanDown ^ 2) 4 1 q11EdgeS002G030082F03AtanH5 q11EdgeS002G030082F03AtanH4 q11EdgeS002G030082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c7053725ae9cb679 : q11EdgeS002G030082F03AtanH3 = N3.frac (564717444509933561763963499846461111283720224175) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanH3_exact : hsum (-q11EdgeS002G030082F03AtanDown ^ 2) 3 3 = q11EdgeS002G030082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge8 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (-81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F03AtanH3 = N3.frac (564717444509933561763963499846461111283720224175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c7053725ae9cb679
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F03AtanH4 = N3.frac (830404710439149371518607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_febb5e9b302ed22a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-81310060656465121321 : Int) * (830404710439149371518607 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-67520257375221590731106293648423246263919847 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH4) = N3.frac (-67520257375221590731106293648423246263919847) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-67520257375221590731106293648423246263919847 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564717444509933561763963499846461111283720224175 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH4)) = N3.frac (564717444509933561763963499846461111283720224175) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564717444509933561763963499846461111283720224175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564717444509933561763963499846461111283720224175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH4)) = q11EdgeS002G030082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F03AtanDown ^ 2) 3 2 q11EdgeS002G030082F03AtanH4 q11EdgeS002G030082F03AtanH3 q11EdgeS002G030082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bfcc302855a80d2d : q11EdgeS002G030082F03AtanH2 = N3.frac (298702302597031960672141162289756886462095313223418574772900516982631133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanH2_exact : hsum (-q11EdgeS002G030082F03AtanDown ^ 2) 2 4 = q11EdgeS002G030082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge8 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (-81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F03AtanH2 = N3.frac (298702302597031960672141162289756886462095313223418574772900516982631133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bfcc302855a80d2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F03AtanH3 = N3.frac (564717444509933561763963499846461111283720224175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c7053725ae9cb679
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-81310060656465121321 : Int) * (564717444509933561763963499846461111283720224175 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-45917209666866674225340199023355689438668826742258579515262692135175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH3) = N3.frac (-45917209666866674225340199023355689438668826742258579515262692135175) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-45917209666866674225340199023355689438668826742258579515262692135175 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298702302597031960672141162289756886462095313223418574772900516982631133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH3)) = N3.frac (298702302597031960672141162289756886462095313223418574772900516982631133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298702302597031960672141162289756886462095313223418574772900516982631133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298702302597031960672141162289756886462095313223418574772900516982631133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH3)) = q11EdgeS002G030082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F03AtanDown ^ 2) 2 3 q11EdgeS002G030082F03AtanH3 q11EdgeS002G030082F03AtanH2 q11EdgeS002G030082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f068867830bb0a09 : q11EdgeS002G030082F03AtanH1 = N3.frac (37620137340318912406383484244133906897600106552675652331772899506392420615340297782694546821787) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanH1_exact : hsum (-q11EdgeS002G030082F03AtanDown ^ 2) 1 5 = q11EdgeS002G030082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge8 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (-81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F03AtanH1 = N3.frac (37620137340318912406383484244133906897600106552675652331772899506392420615340297782694546821787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f068867830bb0a09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F03AtanH2 = N3.frac (298702302597031960672141162289756886462095313223418574772900516982631133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bfcc302855a80d2d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-81310060656465121321 : Int) * (298702302597031960672141162289756886462095313223418574772900516982631133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-24287502342390467857392077671401518631029362270849579982975997676545804286164547574636686693 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH2) = N3.frac (-24287502342390467857392077671401518631029362270849579982975997676545804286164547574636686693) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-24287502342390467857392077671401518631029362270849579982975997676545804286164547574636686693 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37620137340318912406383484244133906897600106552675652331772899506392420615340297782694546821787 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH2)) = N3.frac (37620137340318912406383484244133906897600106552675652331772899506392420615340297782694546821787) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37620137340318912406383484244133906897600106552675652331772899506392420615340297782694546821787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37620137340318912406383484244133906897600106552675652331772899506392420615340297782694546821787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH2)) = q11EdgeS002G030082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F03AtanDown ^ 2) 1 4 q11EdgeS002G030082F03AtanH2 q11EdgeS002G030082F03AtanH1 q11EdgeS002G030082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91967f0611910e18 : q11EdgeS002G030082F03AtanH0 = N3.frac (8529938071257633525199056699102764476005526700066266070904071946806585270018602275086989045202145390211315856229799213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanH0_exact : hsum (-q11EdgeS002G030082F03AtanDown ^ 2) 0 6 = q11EdgeS002G030082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge8 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (-81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082F03AtanH0 = N3.frac (8529938071257633525199056699102764476005526700066266070904071946806585270018602275086989045202145390211315856229799213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_91967f0611910e18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082F03AtanH1 = N3.frac (37620137340318912406383484244133906897600106552675652331772899506392420615340297782694546821787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f068867830bb0a09
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-81310060656465121321 : Int) * (37620137340318912406383484244133906897600106552675652331772899506392420615340297782694546821787 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-3058895649045879210122922584586888657054335693907223123480343550378851121262397947412990621369153250869517921020627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH1) = N3.frac (-3058895649045879210122922584586888657054335693907223123480343550378851121262397947412990621369153250869517921020627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-3058895649045879210122922584586888657054335693907223123480343550378851121262397947412990621369153250869517921020627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8529938071257633525199056699102764476005526700066266070904071946806585270018602275086989045202145390211315856229799213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH1)) = N3.frac (8529938071257633525199056699102764476005526700066266070904071946806585270018602275086989045202145390211315856229799213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8529938071257633525199056699102764476005526700066266070904071946806585270018602275086989045202145390211315856229799213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8529938071257633525199056699102764476005526700066266070904071946806585270018602275086989045202145390211315856229799213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082F03AtanDown ^ 2)) * q11EdgeS002G030082F03AtanH1)) = q11EdgeS002G030082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082F03AtanDown ^ 2) 0 5 q11EdgeS002G030082F03AtanH1 q11EdgeS002G030082F03AtanH0 q11EdgeS002G030082F03AtanH1_exact hBridge33
theorem q11EdgeS002G030082F03AtanP0_exact : (q11EdgeS002G030082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G030082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f379e4849253ee3e : q11EdgeS002G030082F03AtanP1 = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanP1_exact : (q11EdgeS002G030082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G030082F03AtanP1 = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f379e4849253ee3e
  have hBridge2 : q11EdgeS002G030082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge10 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (81310060656465121321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F03AtanP0 * (q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81310060656465121321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (81310060656465121321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F03AtanP0 * (q11EdgeS002G030082F03AtanDown ^ 2)) = q11EdgeS002G030082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03AtanDown ^ 2) 0 q11EdgeS002G030082F03AtanP0 q11EdgeS002G030082F03AtanP1 q11EdgeS002G030082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e5092bed3997d70b : q11EdgeS002G030082F03AtanP2 = N3.frac (6611325963958037235982034030995248785041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanP2_exact : (q11EdgeS002G030082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G030082F03AtanP2 = N3.frac (6611325963958037235982034030995248785041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e5092bed3997d70b
  have hBridge2 : q11EdgeS002G030082F03AtanP1 = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f379e4849253ee3e
  have hBridge3 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge10 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81310060656465121321 : Int) * (81310060656465121321 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (6611325963958037235982034030995248785041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F03AtanP1 * (q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (6611325963958037235982034030995248785041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6611325963958037235982034030995248785041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (6611325963958037235982034030995248785041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F03AtanP1 * (q11EdgeS002G030082F03AtanDown ^ 2)) = q11EdgeS002G030082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03AtanDown ^ 2) 1 q11EdgeS002G030082F03AtanP1 q11EdgeS002G030082F03AtanP2 q11EdgeS002G030082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87bc15f50064f932 : q11EdgeS002G030082F03AtanP3 = N3.frac (537567315149090746162323533454247015160257480506517914959161) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanP3_exact : (q11EdgeS002G030082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G030082F03AtanP3 = N3.frac (537567315149090746162323533454247015160257480506517914959161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_87bc15f50064f932
  have hBridge2 : q11EdgeS002G030082F03AtanP2 = N3.frac (6611325963958037235982034030995248785041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e5092bed3997d70b
  have hBridge3 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge10 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6611325963958037235982034030995248785041 : Int) * (81310060656465121321 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (537567315149090746162323533454247015160257480506517914959161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F03AtanP2 * (q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (537567315149090746162323533454247015160257480506517914959161) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (537567315149090746162323533454247015160257480506517914959161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (537567315149090746162323533454247015160257480506517914959161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F03AtanP2 * (q11EdgeS002G030082F03AtanDown ^ 2)) = q11EdgeS002G030082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03AtanDown ^ 2) 2 q11EdgeS002G030082F03AtanP2 q11EdgeS002G030082F03AtanP3 q11EdgeS002G030082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_af1246ccaf619b7d : q11EdgeS002G030082F03AtanP4 = N3.frac (43709631001705670273455394126864965605797114365314355254713354034585586625371681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanP4_exact : (q11EdgeS002G030082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G030082F03AtanP4 = N3.frac (43709631001705670273455394126864965605797114365314355254713354034585586625371681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_af1246ccaf619b7d
  have hBridge2 : q11EdgeS002G030082F03AtanP3 = N3.frac (537567315149090746162323533454247015160257480506517914959161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_87bc15f50064f932
  have hBridge3 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge10 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (537567315149090746162323533454247015160257480506517914959161 : Int) * (81310060656465121321 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (43709631001705670273455394126864965605797114365314355254713354034585586625371681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F03AtanP3 * (q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (43709631001705670273455394126864965605797114365314355254713354034585586625371681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43709631001705670273455394126864965605797114365314355254713354034585586625371681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (43709631001705670273455394126864965605797114365314355254713354034585586625371681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F03AtanP3 * (q11EdgeS002G030082F03AtanDown ^ 2)) = q11EdgeS002G030082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03AtanDown ^ 2) 3 q11EdgeS002G030082F03AtanP3 q11EdgeS002G030082F03AtanP4 q11EdgeS002G030082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a0d0a4ba84048cbd : q11EdgeS002G030082F03AtanP5 = N3.frac (3554032748020396370705730097776556516679580228664667087359858235941691937037220858393435544382710601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanP5_exact : (q11EdgeS002G030082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G030082F03AtanP5 = N3.frac (3554032748020396370705730097776556516679580228664667087359858235941691937037220858393435544382710601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a0d0a4ba84048cbd
  have hBridge2 : q11EdgeS002G030082F03AtanP4 = N3.frac (43709631001705670273455394126864965605797114365314355254713354034585586625371681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_af1246ccaf619b7d
  have hBridge3 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge10 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43709631001705670273455394126864965605797114365314355254713354034585586625371681 : Int) * (81310060656465121321 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3554032748020396370705730097776556516679580228664667087359858235941691937037220858393435544382710601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F03AtanP4 * (q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (3554032748020396370705730097776556516679580228664667087359858235941691937037220858393435544382710601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3554032748020396370705730097776556516679580228664667087359858235941691937037220858393435544382710601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3554032748020396370705730097776556516679580228664667087359858235941691937037220858393435544382710601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F03AtanP4 * (q11EdgeS002G030082F03AtanDown ^ 2)) = q11EdgeS002G030082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03AtanDown ^ 2) 4 q11EdgeS002G030082F03AtanP4 q11EdgeS002G030082F03AtanP5 q11EdgeS002G030082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_391ed8c2a710cba8 : q11EdgeS002G030082F03AtanP6 = N3.frac (288978618316601849233881682671862875991376035239211595646958916085678170344836490358368431817809287723135854740297823921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanP6_exact : (q11EdgeS002G030082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G030082F03AtanP6 = N3.frac (288978618316601849233881682671862875991376035239211595646958916085678170344836490358368431817809287723135854740297823921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_391ed8c2a710cba8
  have hBridge2 : q11EdgeS002G030082F03AtanP5 = N3.frac (3554032748020396370705730097776556516679580228664667087359858235941691937037220858393435544382710601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a0d0a4ba84048cbd
  have hBridge3 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9017209139 : Int) * (9017209139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (81310060656465121321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082F03AtanDown ^ 2) = (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanDown) := pow_two q11EdgeS002G030082F03AtanDown
  have hBridge10 : (q11EdgeS002G030082F03AtanDown ^ 2) = N3.frac (81310060656465121321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3554032748020396370705730097776556516679580228664667087359858235941691937037220858393435544382710601 : Int) * (81310060656465121321 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (288978618316601849233881682671862875991376035239211595646958916085678170344836490358368431817809287723135854740297823921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082F03AtanP5 * (q11EdgeS002G030082F03AtanDown ^ 2)) = N3.frac (288978618316601849233881682671862875991376035239211595646958916085678170344836490358368431817809287723135854740297823921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288978618316601849233881682671862875991376035239211595646958916085678170344836490358368431817809287723135854740297823921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (288978618316601849233881682671862875991376035239211595646958916085678170344836490358368431817809287723135854740297823921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082F03AtanP5 * (q11EdgeS002G030082F03AtanDown ^ 2)) = q11EdgeS002G030082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082F03AtanDown ^ 2) 5 q11EdgeS002G030082F03AtanP5 q11EdgeS002G030082F03AtanP6 q11EdgeS002G030082F03AtanP5_exact hBridge19
def q11EdgeS002G030082F03AtanSeries : QI := ⟨((75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341 : Rat) / (45045 * 2 ^ 494)), ((75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G030082F03AtanShifted : QI := ⟨((75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341 : Rat) / (45045 * 2 ^ 494)), ((75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G030082F03AtanPositive : QI := ⟨((67585246737076037271663682121457440423339793283648987741396967495006193814901967837135608964702815790151406839880085436889043430452667091446055752315812950561895727313 : Rat) / (859165191650390625 * 2 ^ 494)), ((67585246737116003642266764795181114708042856065897455435832871403335960734723702104446600124041964300354843644034591620182046517734241385074640464031561212267066572591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G030082F03AtanValue : QI := ⟨((845526459761 : Rat) / 549755813888), ((422763229881 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_4863bdd9d0e906f5 : q11EdgeS002G030082F03AtanSeries.lo = N3.frac (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c00179315a0654a0 : q11EdgeS002G030082F03AtanSeries.hi = N3.frac (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanSeries_exact : atser q11EdgeS002G030082F03AtanRatio = q11EdgeS002G030082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082F03AtanRatio q11EdgeS002G030082F03AtanDown q11EdgeS002G030082F03AtanUp q11EdgeS002G030082F03AtanH0 q11EdgeS002G030082F03AtanP6 q11EdgeS002G030082F03AtanSeries
    q11EdgeS002G030082F03AtanDown_exact q11EdgeS002G030082F03AtanUp_exact q11EdgeS002G030082F03AtanH0_exact q11EdgeS002G030082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F03AtanDown = N3.frac (9017209139) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G030082F03AtanUp = N3.frac (36068836557) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082F03AtanH0 = N3.frac (8529938071257633525199056699102764476005526700066266070904071946806585270018602275086989045202145390211315856229799213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_91967f0611910e18
  have hBridge7 : q11EdgeS002G030082F03AtanP6 = N3.frac (288978618316601849233881682671862875991376035239211595646958916085678170344836490358368431817809287723135854740297823921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_391ed8c2a710cba8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9017209139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9017209139 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G030082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9017209139 : Int) * (8529938071257633525199056699102764476005526700066266070904071946806585270018602275086989045202145390211315856229799213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (76916235531248366246937720861328620933201581574346046320161819551057862562194523134920589638389669515020198480010955547598607607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanH0) = N3.frac (76916235531248366246937720861328620933201581574346046320161819551057862562194523134920589638389669515020198480010955547598607607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9017209139 : Int) * (288978618316601849233881682671862875991376035239211595646958916085678170344836490358368431817809287723135854740297823921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2605780638060054990336058057433419863544259670144604851422530555685311304646258382320165208516648292216141131102790009442254014019 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanP6) = N3.frac (2605780638060054990336058057433419863544259670144604851422530555685311304646258382320165208516648292216141131102790009442254014019) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2605780638060054990336058057433419863544259670144604851422530555685311304646258382320165208516648292216141131102790009442254014019 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2605780638060054990336058057433419863544259670144604851422530555685311304646258382320165208516648292216141131102790009442254014019 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanP6) / (13 : Rat)) = N3.frac (2605780638060054990336058057433419863544259670144604851422530555685311304646258382320165208516648292216141131102790009442254014019) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((76916235531248366246937720861328620933201581574346046320161819551057862562194523134920589638389669515020198480010955547598607607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2605780638060054990336058057433419863544259670144604851422530555685311304646258382320165208516648292216141131102790009442254014019 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanH0) - ((q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanP6) / (13 : Rat))) = N3.frac (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((76916235531248366246937720861328620933201581574346046320161819551057862562194523134920589638389669515020198480010955547598607607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2605780638060054990336058057433419863544259670144604851422530555685311304646258382320165208516648292216141131102790009442254014019 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (75551143753545113578178171701873821808742352555090050567914403650791393593213460489562911434297800514821480427575711589741762070025319271009895925154011 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanH0) + ((q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanP6) / (13 : Rat))) = N3.frac (75551143753545113578178171701873821808742352555090050567914403650791393593213460489562911434297800514821480427575711589741762070025319271009895925154011) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36068836557 : Int) * 274877906944 - (9017209139 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G030082F03AtanUp - q11EdgeS002G030082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((75551143753545113578178171701873821808742352555090050567914403650791393593213460489562911434297800514821480427575711589741762070025319271009895925154011 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanH0) + ((q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G030082F03AtanUp - q11EdgeS002G030082F03AtanDown)) = N3.frac (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G030082F03AtanSeries.lo = N3.frac (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4863bdd9d0e906f5
  have hBridge52 : q11EdgeS002G030082F03AtanSeries.hi = N3.frac (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c00179315a0654a0
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanH0) - ((q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanP6) / (13 : Rat))) = q11EdgeS002G030082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanH0) + ((q11EdgeS002G030082F03AtanDown * q11EdgeS002G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G030082F03AtanUp - q11EdgeS002G030082F03AtanDown)) = q11EdgeS002G030082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_67c3a3b25418adfe : q11EdgeS002G030082F03AtanShifted.lo = N3.frac (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d75dcdca0d7c9df : q11EdgeS002G030082F03AtanShifted.hi = N3.frac (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanShifted_exact : atanS q11EdgeS002G030082F03AtanReduced = q11EdgeS002G030082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082F03AtanReduced q11EdgeS002G030082F03AtanRatio q11EdgeS002G030082F03AtanIndex q11EdgeS002G030082F03AtanSeries q11EdgeS002G030082F03AtanShifted
    q11EdgeS002G030082F03AtanIndex_exact q11EdgeS002G030082F03AtanRatio_exact q11EdgeS002G030082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F03AtanSeries.lo = N3.frac (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4863bdd9d0e906f5
  have hBridge5 : q11EdgeS002G030082F03AtanSeries.hi = N3.frac (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c00179315a0654a0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G030082F03AtanSeries.lo) = N3.frac (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G030082F03AtanSeries.hi) = N3.frac (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G030082F03AtanShifted.lo = N3.frac (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_67c3a3b25418adfe
  have hBridge17 : q11EdgeS002G030082F03AtanShifted.hi = N3.frac (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d75dcdca0d7c9df
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G030082F03AtanSeries.lo) = q11EdgeS002G030082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G030082F03AtanSeries.hi) = q11EdgeS002G030082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G030082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d44b316f00f94887 : q11EdgeS002G030082F03AtanPositive.lo = N3.frac (67585246737076037271663682121457440423339793283648987741396967495006193814901967837135608964702815790151406839880085436889043430452667091446055752315812950561895727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8803240d6b13f9f7 : q11EdgeS002G030082F03AtanPositive.hi = N3.frac (67585246737116003642266764795181114708042856065897455435832871403335960734723702104446600124041964300354843644034591620182046517734241385074640464031561212267066572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082F03AtanPositive_exact : atanP q11EdgeS002G030082F03AtanMagnitude = q11EdgeS002G030082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082F03AtanMagnitude q11EdgeS002G030082F03AtanReduced q11EdgeS002G030082F03AtanShifted q11EdgeS002G030082F03AtanPositive
    q11EdgeS002G030082F03AtanReduced_exact q11EdgeS002G030082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F03AtanMagnitude = N3.frac (1853305382932599544581) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (1 : Int) * 60796600287500000000 < (1853305382932599544581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1792508782645099544580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082F03AtanShifted.lo = N3.frac (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_67c3a3b25418adfe
  have hBridge24 : q11EdgeS002G030082F03AtanShifted.hi = N3.frac (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d75dcdca0d7c9df
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (75551143755640502399675490894500656428026523067087476173812659140415696058627341880479264039496410171103175135459522648030034709066347503352996544643291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67585246737076037271663682121457440423339793283648987741396967495006193814901967837135608964702815790151406839880085436889043430452667091446055752315812950561895727313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082F03AtanShifted.hi) = N3.frac (67585246737076037271663682121457440423339793283648987741396967495006193814901967837135608964702815790151406839880085436889043430452667091446055752315812950561895727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (75551143753545113560120111880117640725713470217076450913552684136689281972855323738663704093099229925342735532555338924683904031482984505575075608002341 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67585246737116003642266764795181114708042856065897455435832871403335960734723702104446600124041964300354843644034591620182046517734241385074640464031561212267066572591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082F03AtanShifted.lo) = N3.frac (67585246737116003642266764795181114708042856065897455435832871403335960734723702104446600124041964300354843644034591620182046517734241385074640464031561212267066572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082F03AtanPositive.lo = N3.frac (67585246737076037271663682121457440423339793283648987741396967495006193814901967837135608964702815790151406839880085436889043430452667091446055752315812950561895727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d44b316f00f94887
  have hBridge46 : q11EdgeS002G030082F03AtanPositive.hi = N3.frac (67585246737116003642266764795181114708042856065897455435832871403335960734723702104446600124041964300354843644034591620182046517734241385074640464031561212267066572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8803240d6b13f9f7
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67585246737076037271663682121457440423339793283648987741396967495006193814901967837135608964702815790151406839880085436889043430452667091446055752315812950561895727313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67585246737076037271663682121457440423339793283648987741396967495006193814901967837135608964702815790151406839880085436889043430452667091446055752315812950561895727313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082F03AtanShifted.hi) = q11EdgeS002G030082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67585246737116003642266764795181114708042856065897455435832871403335960734723702104446600124041964300354843644034591620182046517734241385074640464031561212267066572591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67585246737116003642266764795181114708042856065897455435832871403335960734723702104446600124041964300354843644034591620182046517734241385074640464031561212267066572591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082F03AtanShifted.lo) = q11EdgeS002G030082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082F03AtanValue_exact : atanI q11EdgeS002G030082F03AtanArgument = q11EdgeS002G030082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082F03AtanArgument q11EdgeS002G030082F03AtanMagnitude q11EdgeS002G030082F03AtanPositive q11EdgeS002G030082F03AtanValue
    q11EdgeS002G030082F03AtanMagnitude_exact q11EdgeS002G030082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F03AtanArgument = N3.frac (1853305382932599544581) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (0 : Int) * 60796600287500000000 ≤ (1853305382932599544581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1853305382932599544581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082F03AtanPositive.lo = N3.frac (67585246737076037271663682121457440423339793283648987741396967495006193814901967837135608964702815790151406839880085436889043430452667091446055752315812950561895727313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d44b316f00f94887
  have hBridge10 : q11EdgeS002G030082F03AtanPositive.hi = N3.frac (67585246737116003642266764795181114708042856065897455435832871403335960734723702104446600124041964300354843644034591620182046517734241385074640464031561212267066572591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8803240d6b13f9f7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1691052919522 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67585246737076037271663682121457440423339793283648987741396967495006193814901967837135608964702815790151406839880085436889043430452667091446055752315812950561895727313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42102564494629205180624590998376399661303217107775077036938821271458622774515783501143885970133503411341203004211793743357789294626576694847922973851384978296052645888 rfl
  have hInt13 : (67585246737076037271663682121457440423339793283648987741396967495006193814901967837135608964702815790151406839880085436889043430452667091446055752315812950561895727313 : Int) * 1099511627776 < ((1691052919522 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1840924083178254213932923756633967914461033934832305928827030368017899092714323485830860408771182788938298280901881671743915100521404808783902331748615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G030082F03AtanPositive.lo) = N3.frac (1691052919522) 1099511627776 := root129_rdn_cert (1691052919522 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1691052919524 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67585246737116003642266764795181114708042856065897455435832871403335960734723702104446600124041964300354843644034591620182046517734241385074640464031561212267066572591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42102565114916051175486492244863048608275118056138178416755281039854824901712272535101702486814962656530114717044958776613239338921157132906166709546226466087675887615 rfl
  have hInt17 : (67585246737116003642266764795181114708042856065897455435832871403335960734723702104446600124041964300354843644034591620182046517734241385074640464031561212267066572591 : Int) * 1099511627776 ≤ (1691052919524 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1840923462891408219071022510147318967489132986469204549010570599621696965517834451873043892089723543749386568068716638488465056226824370725658596053773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G030082F03AtanPositive.hi) = N3.frac (1691052919524) 1099511627776 := root129_rup_cert (1691052919524 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082F03AtanValue.lo = N3.frac (845526459761) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G030082F03AtanValue.hi = N3.frac (422763229881) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691052919522 : Int) * 549755813888 = (845526459761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082F03AtanPositive.lo) = q11EdgeS002G030082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691052919524 : Int) * 274877906944 = (422763229881 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082F03AtanPositive.hi) = q11EdgeS002G030082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082F03 : EV := ⟨⟨((5334075014133 : Rat) / 1099511627776), ((5334075014141 : Rat) / 1099511627776)⟩, ⟨((3899896786013 : Rat) / 2199023255552), ((3899896786015 : Rat) / 2199023255552)⟩, ⟨((845526459761 : Rat) / 549755813888), ((422763229881 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G030082F03AtU_exact : edge q11EdgeS002G030082F03U q11EdgeS002G030082Y = q11EdgeS002G030082F03 := by
  refine q11Edge082_exact q11EdgeS002G030082F03U q11EdgeS002G030082Y q11EdgeS002G030082F03LogArgument q11EdgeS002G030082F03AtanArgument q11EdgeS002G030082F03LogValue q11EdgeS002G030082F03AtanValue q11EdgeS002G030082F03
    q11EdgeS002G030082F03LogArgument_exact q11EdgeS002G030082F03AtanArgument_exact q11EdgeS002G030082F03LogValue_exact q11EdgeS002G030082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082F03U = N3.frac (1853305382932599544581) (314755472843930845000) := rfl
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
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (1853305382932599544581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1853305382932599544581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082F03LogValue.lo = N3.frac (3899896786013) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G030082F03LogValue.hi = N3.frac (3899896786015) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3899896786013 : Int) * (2199023255552 : Int) = (3899896786013 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.lo) = N3.frac (3899896786013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3899896786015 : Int) * (2199023255552 : Int) = (3899896786015 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.hi) = N3.frac (3899896786015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082F03AtanValue.lo = N3.frac (845526459761) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G030082F03AtanValue.hi = N3.frac (422763229881) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3899896786013 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1700873530461 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.lo) - (1 : Rat)) = N3.frac (1700873530461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1853305382932599544581 : Int) * (1700873530461 : Int) * (692154604596069934776650301440000 : Int) = (3152238069690946120999806230981841 : Int) * 314755472843930845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.lo) - (1 : Rat))) = N3.frac (3152238069690946120999806230981841) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (845526459761 : Int) * (1081491569681359273088516096 : Int) = (321282088791215436133046875 : Int) * 62951094568786169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082F03AtanValue.lo) = N3.frac (321282088791215436133046875) (1081491569681359273088516096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23867400158485170164712079360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3152238069690946120999806230981841 : Int) * 1081491569681359273088516096 + (321282088791215436133046875 : Int) * 692154604596069934776650301440000) * (23867400158485170164712079360000 : Int) = (115788227810942206900860559689029 : Int) * 692154604596069934776650301440000 * 1081491569681359273088516096 := rfl
  have hBridge57 : ((q11EdgeS002G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F03AtanValue.lo)) = N3.frac (115788227810942206900860559689029) (23867400158485170164712079360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3899896786015 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1700873530463 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.hi) - (1 : Rat)) = N3.frac (1700873530463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1853305382932599544581 : Int) * (1700873530463 : Int) * (692154604596069934776650301440000 : Int) = (3152238069694652731765671430071003 : Int) * 314755472843930845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.hi) - (1 : Rat))) = N3.frac (3152238069694652731765671430071003) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540745784840679636544258048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (422763229881 : Int) * (540745784840679636544258048 : Int) = (160641044395797707442421875 : Int) * 62951094568786169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082F03AtanValue.hi) = N3.frac (160641044395797707442421875) (540745784840679636544258048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540745784840679636544258048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (692154604596069934776650301440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3152238069694652731765671430071003 : Int) * 540745784840679636544258048 + (160641044395797707442421875 : Int) * 692154604596069934776650301440000) * (692154604596069934776650301440000 : Int) = (3357858606521273797291971430071003 : Int) * 692154604596069934776650301440000 * 540745784840679636544258048 := rfl
  have hBridge77 : ((q11EdgeS002G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F03AtanValue.hi)) = N3.frac (3357858606521273797291971430071003) (692154604596069934776650301440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23867400158485170164712079360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5334075014133 : Int) * 23867400158485170164712079360000 ≤ (115788227810942206900860559689029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17628607619479588814866563989504 rfl
  have hInt80 : (115788227810942206900860559689029 : Int) * 1099511627776 < ((5334075014133 : Int)+1) * 23867400158485170164712079360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6238792539005581349845515370495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F03AtanValue.lo))) = N3.frac (5334075014133) 1099511627776 := root129_rdn_cert (5334075014133 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (692154604596069934776650301440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5334075014141 : Int)-1) * 692154604596069934776650301440000 < (3357858606521273797291971430071003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8995301282333418051801425379327 rfl
  have hInt84 : (3357858606521273797291971430071003 : Int) * 1099511627776 ≤ (5334075014141 : Int) * 692154604596069934776650301440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 683159303313736516724848876060672 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F03AtanValue.hi))) = N3.frac (5334075014141) 1099511627776 := root129_rup_cert (5334075014141 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082F03.g.lo = N3.frac (5334075014133) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5334075014133 : Int) * 1099511627776 = (5334075014133 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F03AtanValue.lo))) = q11EdgeS002G030082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082F03.g.hi = N3.frac (5334075014141) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5334075014141 : Int) * 1099511627776 = (5334075014141 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082F03AtanValue.hi))) = q11EdgeS002G030082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082F03.l.lo = N3.frac (3899896786013) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3899896786013 : Int) * 2199023255552 = (3899896786013 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.lo) = q11EdgeS002G030082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082F03.l.hi = N3.frac (3899896786015) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3899896786015 : Int) * 2199023255552 = (3899896786015 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082F03LogValue.hi) = q11EdgeS002G030082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082F03.a.lo = N3.frac (845526459761) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (845526459761 : Int) * 549755813888 = (845526459761 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G030082F03AtanValue.lo = q11EdgeS002G030082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082F03.a.hi = N3.frac (422763229881) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (422763229881 : Int) * 274877906944 = (422763229881 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G030082F03AtanValue.hi = q11EdgeS002G030082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082F03_exact : edge (q11EdgeS002G030082X + frequencyEdge 3) q11EdgeS002G030082Y = q11EdgeS002G030082F03 := by
  rw [q11EdgeS002G030082F03U_exact]
  exact q11EdgeS002G030082F03AtU_exact

end Li2Lean.P0.Q11Data
end
