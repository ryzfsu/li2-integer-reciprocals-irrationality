/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082P04U : Rat := ((20703793499743138331 : Rat) / 12501340258005845000)
def q11EdgeS000G013082P04LogArgument : Rat := ((428734920867611875150233274917001465561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082P04AtanArgument : Rat := ((20703793499743138331 : Rat) / 296404432500000000)
theorem q11EdgeS000G013082P04U_exact : q11EdgeS000G013082X - pinnedEdge 4 = q11EdgeS000G013082P04U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 32 - (24 : Int) * 12501340258005845000) * (12501340258005845000 : Int) = (20703793499743138331 : Int) * 12501340258005845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G013082X - pinnedEdge 4) = N3.frac (20703793499743138331) (12501340258005845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082P04U = N3.frac (20703793499743138331) (12501340258005845000) := rfl
  have hInt9 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20703793499743138331 : Int) * 12501340258005845000 = (20703793499743138331 : Int) * 12501340258005845000 := rfl
  have hBridge12 : (q11EdgeS000G013082X - pinnedEdge 4) = q11EdgeS000G013082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082P04LogArgument_exact : q11EdgeS000G013082P04U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082P04LogArgument := by
  have hBridge1 : q11EdgeS000G013082P04U = N3.frac (20703793499743138331) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20703793499743138331 : Int) * (20703793499743138331 : Int) * (156283508246437647231616054164025000000 : Int) = (428647065280006228093983274917001465561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082P04U * q11EdgeS000G013082P04U) = N3.frac (428647065280006228093983274917001465561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04U ^ 2) = (q11EdgeS000G013082P04U * q11EdgeS000G013082P04U) := pow_two q11EdgeS000G013082P04U
  have hBridge8 : (q11EdgeS000G013082P04U ^ 2) = N3.frac (428647065280006228093983274917001465561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((428647065280006228093983274917001465561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (428734920867611875150233274917001465561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082P04U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (428734920867611875150233274917001465561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082P04LogArgument = N3.frac (428734920867611875150233274917001465561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (428734920867611875150233274917001465561 : Int) * 156283508246437647231616054164025000000 = (428734920867611875150233274917001465561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082P04U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082P04AtanArgument_exact : q11EdgeS000G013082P04U / q11EdgeS000G013082Y = q11EdgeS000G013082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G013082P04U = N3.frac (20703793499743138331) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20703793499743138331 : Int) * 2500268051601169 * (296404432500000000 : Int) = (20703793499743138331 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082P04U / q11EdgeS000G013082Y) = N3.frac (20703793499743138331) (296404432500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082P04AtanArgument = N3.frac (20703793499743138331) (296404432500000000) := rfl
  have hInt10 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20703793499743138331 : Int) * 296404432500000000 = (20703793499743138331 : Int) * 296404432500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082P04U / q11EdgeS000G013082Y) = q11EdgeS000G013082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082P04LogK : Int := 2
def q11EdgeS000G013082P04LogDown : Rat := ((754076735313 : Rat) / 1099511627776)
def q11EdgeS000G013082P04LogUp : Rat := ((377038367657 : Rat) / 549755813888)
def q11EdgeS000G013082P04LogY : Rat := ((-345434892463 : Rat) / 1853588363089)
theorem q11EdgeS000G013082P04LogK_exact : logRed q11EdgeS000G013082P04LogArgument = q11EdgeS000G013082P04LogK := by
  have hBridge1 : q11EdgeS000G013082P04LogArgument = N3.frac (428734920867611875150233274917001465561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (30237385176158538225977430303690392041 : Int) * 428734920867611875150233274917001465561 + (-82950677817531849671161710061255848306 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082P04LogArgument.num = (428734920867611875150233274917001465561 : Int) ∧ q11EdgeS000G013082P04LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (30237385176158538225977430303690392041) (-82950677817531849671161710061255848306) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 428734920867611875150233274917001465561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (428734920867611875150233274917001465561 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 428734920867611875150233274917001465561 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625134032985750588926464216656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428734920867611875150233274917001465561 : Int) * 1 * (625134032985750588926464216656100000000 : Int) = (428734920867611875150233274917001465561 : Int) * 156283508246437647231616054164025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082P04LogArgument / pow2z (2 : Int)) = N3.frac (428734920867611875150233274917001465561) (625134032985750588926464216656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (625134032985750588926464216656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625134032985750588926464216656099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (428734920867611875150233274917001465561 : Int) * 3 ≤ (4 : Int) * 625134032985750588926464216656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1214331369340166730255157041873395603317 rfl
  have hBridge42 : (q11EdgeS000G013082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (625134032985750588926464216656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625134032985750588926464216656099999999 rfl
  have hInt45 : (2 : Int) * 625134032985750588926464216656100000000 ≤ (428734920867611875150233274917001465561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35936696631334447597771391438804396683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G013082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 428734920867611875150233274917001465561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G013082P04LogDown_exact : rdn (q11EdgeS000G013082P04LogArgument / pow2z q11EdgeS000G013082P04LogK) = q11EdgeS000G013082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P04LogArgument = N3.frac (428734920867611875150233274917001465561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (625134032985750588926464216656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (428734920867611875150233274917001465561 : Int) * 1 * (625134032985750588926464216656100000000 : Int) = (428734920867611875150233274917001465561 : Int) * 156283508246437647231616054164025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P04LogArgument / pow2z q11EdgeS000G013082P04LogK) = N3.frac (428734920867611875150233274917001465561) (625134032985750588926464216656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (625134032985750588926464216656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754076735313 : Int) * 625134032985750588926464216656100000000 ≤ (428734920867611875150233274917001465561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 618425097685446725763787049093415022336 rfl
  have hInt18 : (428734920867611875150233274917001465561 : Int) * 1099511627776 < ((754076735313 : Int)+1) * 625134032985750588926464216656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6708935300303863162677167562684977663 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082P04LogArgument / pow2z q11EdgeS000G013082P04LogK)) = N3.frac (754076735313) 1099511627776 := root129_rdn_cert (754076735313 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P04LogDown = N3.frac (754076735313) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754076735313 : Int) * 1099511627776 = (754076735313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082P04LogArgument / pow2z q11EdgeS000G013082P04LogK)) = q11EdgeS000G013082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P04LogUp_exact : rup (q11EdgeS000G013082P04LogArgument / pow2z q11EdgeS000G013082P04LogK) = q11EdgeS000G013082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P04LogArgument = N3.frac (428734920867611875150233274917001465561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (625134032985750588926464216656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (428734920867611875150233274917001465561 : Int) * 1 * (625134032985750588926464216656100000000 : Int) = (428734920867611875150233274917001465561 : Int) * 156283508246437647231616054164025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P04LogArgument / pow2z q11EdgeS000G013082P04LogK) = N3.frac (428734920867611875150233274917001465561) (625134032985750588926464216656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (625134032985750588926464216656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754076735314 : Int)-1) * 625134032985750588926464216656100000000 < (428734920867611875150233274917001465561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 618425097685446725763787049093415022335 rfl
  have hInt18 : (428734920867611875150233274917001465561 : Int) * 1099511627776 ≤ (754076735314 : Int) * 625134032985750588926464216656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6708935300303863162677167562684977664 rfl
  have hBridge19 : (rup (q11EdgeS000G013082P04LogArgument / pow2z q11EdgeS000G013082P04LogK)) = N3.frac (754076735314) 1099511627776 := root129_rup_cert (754076735314 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P04LogUp = N3.frac (377038367657) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754076735314 : Int) * 549755813888 = (377038367657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082P04LogArgument / pow2z q11EdgeS000G013082P04LogK)) = q11EdgeS000G013082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P04LogY_exact : logCoordinate q11EdgeS000G013082P04LogDown = q11EdgeS000G013082P04LogY := by
  have hBridge1 : q11EdgeS000G013082P04LogDown = N3.frac (754076735313) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754076735313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345434892463 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082P04LogDown - (1 : Rat)) = N3.frac (-345434892463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754076735313 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853588363089 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082P04LogDown + (1 : Rat)) = N3.frac (1853588363089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345434892463 : Int) * 1099511627776 * (1853588363089 : Int) = (-345434892463 : Int) * 1099511627776 * (1853588363089 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082P04LogDown - (1 : Rat)) / (q11EdgeS000G013082P04LogDown + (1 : Rat))) = N3.frac (-345434892463) (1853588363089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082P04LogDown = ((q11EdgeS000G013082P04LogDown - (1 : Rat)) / (q11EdgeS000G013082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082P04LogDown = N3.frac (-345434892463) (1853588363089) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt23 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345434892463 : Int) * 1853588363089 = (-345434892463 : Int) * 1853588363089 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082P04LogDown = q11EdgeS000G013082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082P04LogH0 : Rat := ((1678576708718260130270099721466146093847446283110799149667550522408212956754378822433659953918414563436916416553177882036055788 : Rat) / 1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465)
def q11EdgeS000G013082P04LogH1 : Rat := ((164388395586266622463603838611876867779939311038954772729714919541109991897241871092658445639709466467 : Rat) / 482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665)
def q11EdgeS000G013082P04LogH2 : Rat := ((28823526580381089294323638960373345015803471054762230382820012655691588778848 : Rat) / 140534516734065323492617673431730081010151376424108180307086886404437357909865)
def q11EdgeS000G013082P04LogH3 : Rat := ((1201125736419470185631112064717571680755546324179375 : Rat) / 8180623618187832582109859594193964824819095993057013)
def q11EdgeS000G013082P04LogH4 : Rat := ((38867615401946862841698452 : Rat) / 340143192158116891264570179)
def q11EdgeS000G013082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P04LogP1 : Rat := ((119325264930924374206369 : Rat) / 3435789819778958497621921)
def q11EdgeS000G013082P04LogP2 : Rat := ((14238518850835290299039733304351740318600164161 : Rat) / 11804651685696728112712640107061998304212259730241)
def q11EdgeS000G013082P04LogP3 : Rat := ((1699015034099881886288986018501228313579534753143846179685357491741409 : Rat) / 40558302087753340113309573861971163350693037929035549872175147591468212961)
def q11EdgeS000G013082P04LogP4 : Rat := ((202735419065591915836896468989639970201732911118248350493121263883846780878044883416148833921 : Rat) / 139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081)
def q11EdgeS000G013082P04LogP5 : Rat := ((24191457590883731796605576989927272285609402031023394648670629790856980193896672824735861232018059398444109161442849 : Rat) / 478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601)
def q11EdgeS000G013082P04LogP6 : Rat := ((2886652086097422808868507819307424037670771874076785805182519079249196848370286083376255287462225997422220163715720372938497505639325305281 : Rat) / 1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521)
theorem q11EdgeS000G013082P04LogH6_exact : hsum (q11EdgeS000G013082P04LogY ^ 2) 6 0 = q11EdgeS000G013082P04LogH6 := by
  have hBridge1 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt2 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge6 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge8 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082P04LogH5_exact : hsum (q11EdgeS000G013082P04LogY ^ 2) 5 1 = q11EdgeS000G013082P04LogH5 := by
  have hBridge1 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt2 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge6 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge8 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119325264930924374206369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3435789819778958497621921 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH6)) = q11EdgeS000G013082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 5 0 q11EdgeS000G013082P04LogH6 q11EdgeS000G013082P04LogH5 q11EdgeS000G013082P04LogH6_exact hBridge32
theorem q11EdgeS000G013082P04LogH4_exact : hsum (q11EdgeS000G013082P04LogY ^ 2) 4 2 = q11EdgeS000G013082P04LogH4 := by
  have hBridge1 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt2 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge6 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge8 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P04LogH4 = N3.frac (38867615401946862841698452) (340143192158116891264570179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37793688017568543473841131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119325264930924374206369 : Int) * (1 : Int) * (37793688017568543473841131 : Int) = (119325264930924374206369 : Int) * 3435789819778958497621921 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH5) = N3.frac (119325264930924374206369) (37793688017568543473841131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37793688017568543473841131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340143192158116891264570179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37793688017568543473841131 + (119325264930924374206369 : Int) * 9) * (340143192158116891264570179 : Int) = (38867615401946862841698452 : Int) * 9 * 37793688017568543473841131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH5)) = N3.frac (38867615401946862841698452) (340143192158116891264570179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340143192158116891264570179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340143192158116891264570179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38867615401946862841698452 : Int) * 340143192158116891264570179 = (38867615401946862841698452 : Int) * 340143192158116891264570179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH5)) = q11EdgeS000G013082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 4 1 q11EdgeS000G013082P04LogH5 q11EdgeS000G013082P04LogH4 q11EdgeS000G013082P04LogH5_exact hBridge32
theorem q11EdgeS000G013082P04LogH3_exact : hsum (q11EdgeS000G013082P04LogY ^ 2) 3 3 = q11EdgeS000G013082P04LogH3 := by
  have hBridge1 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt2 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge6 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge8 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P04LogH3 = N3.frac (1201125736419470185631112064717571680755546324179375) (8180623618187832582109859594193964824819095993057013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P04LogH4 = N3.frac (38867615401946862841698452) (340143192158116891264570179) := rfl
  have hInt19 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340143192158116891264570179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1168660516883976083158551370599137832117013713293859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119325264930924374206369 : Int) * (38867615401946862841698452 : Int) * (1168660516883976083158551370599137832117013713293859 : Int) = (4637888505070586067508670588347692662647515840788 : Int) * 3435789819778958497621921 * 340143192158116891264570179 := rfl
  have hBridge23 : ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH4) = N3.frac (4637888505070586067508670588347692662647515840788) (1168660516883976083158551370599137832117013713293859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1168660516883976083158551370599137832117013713293859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8180623618187832582109859594193964824819095993057013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1168660516883976083158551370599137832117013713293859 + (4637888505070586067508670588347692662647515840788 : Int) * 7) * (8180623618187832582109859594193964824819095993057013 : Int) = (1201125736419470185631112064717571680755546324179375 : Int) * 7 * 1168660516883976083158551370599137832117013713293859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH4)) = N3.frac (1201125736419470185631112064717571680755546324179375) (8180623618187832582109859594193964824819095993057013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8180623618187832582109859594193964824819095993057013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8180623618187832582109859594193964824819095993057013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1201125736419470185631112064717571680755546324179375 : Int) * 8180623618187832582109859594193964824819095993057013 = (1201125736419470185631112064717571680755546324179375 : Int) * 8180623618187832582109859594193964824819095993057013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH4)) = q11EdgeS000G013082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 3 2 q11EdgeS000G013082P04LogH4 q11EdgeS000G013082P04LogH3 q11EdgeS000G013082P04LogH4_exact hBridge32
theorem q11EdgeS000G013082P04LogH2_exact : hsum (q11EdgeS000G013082P04LogY ^ 2) 2 4 = q11EdgeS000G013082P04LogH2 := by
  have hBridge1 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt2 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge6 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge8 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P04LogH2 = N3.frac (28823526580381089294323638960373345015803471054762230382820012655691588778848) (140534516734065323492617673431730081010151376424108180307086886404437357909865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P04LogH3 = N3.frac (1201125736419470185631112064717571680755546324179375) (8180623618187832582109859594193964824819095993057013) := rfl
  have hInt19 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8180623618187832582109859594193964824819095993057013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28106903346813064698523534686346016202030275284821636061417377280887471581973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119325264930924374206369 : Int) * (1201125736419470185631112064717571680755546324179375 : Int) * (28106903346813064698523534686346016202030275284821636061417377280887471581973 : Int) = (143324646713604919160020854805465762754639153988118864280527074960823439375 : Int) * 3435789819778958497621921 * 8180623618187832582109859594193964824819095993057013 := rfl
  have hBridge23 : ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH3) = N3.frac (143324646713604919160020854805465762754639153988118864280527074960823439375) (28106903346813064698523534686346016202030275284821636061417377280887471581973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28106903346813064698523534686346016202030275284821636061417377280887471581973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140534516734065323492617673431730081010151376424108180307086886404437357909865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28106903346813064698523534686346016202030275284821636061417377280887471581973 + (143324646713604919160020854805465762754639153988118864280527074960823439375 : Int) * 5) * (140534516734065323492617673431730081010151376424108180307086886404437357909865 : Int) = (28823526580381089294323638960373345015803471054762230382820012655691588778848 : Int) * 5 * 28106903346813064698523534686346016202030275284821636061417377280887471581973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH3)) = N3.frac (28823526580381089294323638960373345015803471054762230382820012655691588778848) (140534516734065323492617673431730081010151376424108180307086886404437357909865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140534516734065323492617673431730081010151376424108180307086886404437357909865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140534516734065323492617673431730081010151376424108180307086886404437357909865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28823526580381089294323638960373345015803471054762230382820012655691588778848 : Int) * 140534516734065323492617673431730081010151376424108180307086886404437357909865 = (28823526580381089294323638960373345015803471054762230382820012655691588778848 : Int) * 140534516734065323492617673431730081010151376424108180307086886404437357909865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH3)) = q11EdgeS000G013082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 2 3 q11EdgeS000G013082P04LogH3 q11EdgeS000G013082P04LogH2 q11EdgeS000G013082P04LogH3_exact hBridge32
theorem q11EdgeS000G013082P04LogH1_exact : hsum (q11EdgeS000G013082P04LogY ^ 2) 1 5 = q11EdgeS000G013082P04LogH1 := by
  have hBridge1 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt2 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge6 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge8 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P04LogH1 = N3.frac (164388395586266622463603838611876867779939311038954772729714919541109991897241871092658445639709466467) (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P04LogH2 = N3.frac (28823526580381089294323638960373345015803471054762230382820012655691588778848) (140534516734065323492617673431730081010151376424108180307086886404437357909865) := rfl
  have hInt19 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140534516734065323492617673431730081010151376424108180307086886404437357909865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119325264930924374206369 : Int) * (28823526580381089294323638960373345015803471054762230382820012655691588778848 : Int) * (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 : Int) = (3439374945447514144914650510010235301741675419462014833906814630694467291659428228628916325854082912 : Int) * 3435789819778958497621921 * 140534516734065323492617673431730081010151376424108180307086886404437357909865 := rfl
  have hBridge23 : ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH2) = N3.frac (3439374945447514144914650510010235301741675419462014833906814630694467291659428228628916325854082912) (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 + (3439374945447514144914650510010235301741675419462014833906814630694467291659428228628916325854082912 : Int) * 3) * (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 : Int) = (164388395586266622463603838611876867779939311038954772729714919541109991897241871092658445639709466467 : Int) * 3 * 482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH2)) = N3.frac (164388395586266622463603838611876867779939311038954772729714919541109991897241871092658445639709466467) (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164388395586266622463603838611876867779939311038954772729714919541109991897241871092658445639709466467 : Int) * 482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 = (164388395586266622463603838611876867779939311038954772729714919541109991897241871092658445639709466467 : Int) * 482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH2)) = q11EdgeS000G013082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 1 4 q11EdgeS000G013082P04LogH2 q11EdgeS000G013082P04LogH1 q11EdgeS000G013082P04LogH2_exact hBridge32
theorem q11EdgeS000G013082P04LogH0_exact : hsum (q11EdgeS000G013082P04LogY ^ 2) 0 6 = q11EdgeS000G013082P04LogH0 := by
  have hBridge1 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt2 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge6 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge8 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P04LogH0 = N3.frac (1678576708718260130270099721466146093847446283110799149667550522408212956754378822433659953918414563436916416553177882036055788) (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P04LogH1 = N3.frac (164388395586266622463603838611876867779939311038954772729714919541109991897241871092658445639709466467) (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665) := rfl
  have hInt19 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119325264930924374206369 : Int) * (164388395586266622463603838611876867779939311038954772729714919541109991897241871092658445639709466467 : Int) * (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 : Int) = (19615688854900863787792145756542598638284314867316582753841790516501898801902971842849726579151648167954317668887169543328323 : Int) * 3435789819778958497621921 * 482847061922457324956067564305599897434592906858478273687424314731246573816747328592088587941566150665 := rfl
  have hBridge23 : ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH1) = N3.frac (19615688854900863787792145756542598638284314867316582753841790516501898801902971842849726579151648167954317668887169543328323) (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 + (19615688854900863787792145756542598638284314867316582753841790516501898801902971842849726579151648167954317668887169543328323 : Int) * 1) * (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 : Int) = (1678576708718260130270099721466146093847446283110799149667550522408212956754378822433659953918414563436916416553177882036055788 : Int) * 1 * 1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH1)) = N3.frac (1678576708718260130270099721466146093847446283110799149667550522408212956754378822433659953918414563436916416553177882036055788) (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1678576708718260130270099721466146093847446283110799149667550522408212956754378822433659953918414563436916416553177882036055788 : Int) * 1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 = (1678576708718260130270099721466146093847446283110799149667550522408212956754378822433659953918414563436916416553177882036055788 : Int) * 1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P04LogY ^ 2) * q11EdgeS000G013082P04LogH1)) = q11EdgeS000G013082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 0 5 q11EdgeS000G013082P04LogH1 q11EdgeS000G013082P04LogH0 q11EdgeS000G013082P04LogH1_exact hBridge32
theorem q11EdgeS000G013082P04LogP0_exact : (q11EdgeS000G013082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P04LogP0 := by
  have hBridge1 : q11EdgeS000G013082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082P04LogP1_exact : (q11EdgeS000G013082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P04LogP1 := by
  have hBridge1 : q11EdgeS000G013082P04LogP1 = N3.frac (119325264930924374206369) (3435789819778958497621921) := rfl
  have hBridge2 : q11EdgeS000G013082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt4 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge8 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge10 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119325264930924374206369 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1 * 3435789819778958497621921 := rfl
  have hBridge15 : (q11EdgeS000G013082P04LogP0 * (q11EdgeS000G013082P04LogY ^ 2)) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119325264930924374206369 : Int) * 3435789819778958497621921 = (119325264930924374206369 : Int) * 3435789819778958497621921 := rfl
  have hBridge19 : (q11EdgeS000G013082P04LogP0 * (q11EdgeS000G013082P04LogY ^ 2)) = q11EdgeS000G013082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 0 q11EdgeS000G013082P04LogP0 q11EdgeS000G013082P04LogP1 q11EdgeS000G013082P04LogP0_exact hBridge19
theorem q11EdgeS000G013082P04LogP2_exact : (q11EdgeS000G013082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P04LogP2 := by
  have hBridge1 : q11EdgeS000G013082P04LogP2 = N3.frac (14238518850835290299039733304351740318600164161) (11804651685696728112712640107061998304212259730241) := rfl
  have hBridge2 : q11EdgeS000G013082P04LogP1 = N3.frac (119325264930924374206369) (3435789819778958497621921) := rfl
  have hBridge3 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt4 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge8 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge10 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge9.trans hBridge8
  have hInt11 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11804651685696728112712640107061998304212259730241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119325264930924374206369 : Int) * (119325264930924374206369 : Int) * (11804651685696728112712640107061998304212259730241 : Int) = (14238518850835290299039733304351740318600164161 : Int) * 3435789819778958497621921 * 3435789819778958497621921 := rfl
  have hBridge15 : (q11EdgeS000G013082P04LogP1 * (q11EdgeS000G013082P04LogY ^ 2)) = N3.frac (14238518850835290299039733304351740318600164161) (11804651685696728112712640107061998304212259730241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11804651685696728112712640107061998304212259730241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11804651685696728112712640107061998304212259730241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14238518850835290299039733304351740318600164161 : Int) * 11804651685696728112712640107061998304212259730241 = (14238518850835290299039733304351740318600164161 : Int) * 11804651685696728112712640107061998304212259730241 := rfl
  have hBridge19 : (q11EdgeS000G013082P04LogP1 * (q11EdgeS000G013082P04LogY ^ 2)) = q11EdgeS000G013082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 1 q11EdgeS000G013082P04LogP1 q11EdgeS000G013082P04LogP2 q11EdgeS000G013082P04LogP1_exact hBridge19
theorem q11EdgeS000G013082P04LogP3_exact : (q11EdgeS000G013082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P04LogP3 := by
  have hBridge1 : q11EdgeS000G013082P04LogP3 = N3.frac (1699015034099881886288986018501228313579534753143846179685357491741409) (40558302087753340113309573861971163350693037929035549872175147591468212961) := rfl
  have hBridge2 : q11EdgeS000G013082P04LogP2 = N3.frac (14238518850835290299039733304351740318600164161) (11804651685696728112712640107061998304212259730241) := rfl
  have hBridge3 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt4 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge8 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge10 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge9.trans hBridge8
  have hInt11 : (11804651685696728112712640107061998304212259730241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40558302087753340113309573861971163350693037929035549872175147591468212961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14238518850835290299039733304351740318600164161 : Int) * (119325264930924374206369 : Int) * (40558302087753340113309573861971163350693037929035549872175147591468212961 : Int) = (1699015034099881886288986018501228313579534753143846179685357491741409 : Int) * 11804651685696728112712640107061998304212259730241 * 3435789819778958497621921 := rfl
  have hBridge15 : (q11EdgeS000G013082P04LogP2 * (q11EdgeS000G013082P04LogY ^ 2)) = N3.frac (1699015034099881886288986018501228313579534753143846179685357491741409) (40558302087753340113309573861971163350693037929035549872175147591468212961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40558302087753340113309573861971163350693037929035549872175147591468212961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40558302087753340113309573861971163350693037929035549872175147591468212961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1699015034099881886288986018501228313579534753143846179685357491741409 : Int) * 40558302087753340113309573861971163350693037929035549872175147591468212961 = (1699015034099881886288986018501228313579534753143846179685357491741409 : Int) * 40558302087753340113309573861971163350693037929035549872175147591468212961 := rfl
  have hBridge19 : (q11EdgeS000G013082P04LogP2 * (q11EdgeS000G013082P04LogY ^ 2)) = q11EdgeS000G013082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 2 q11EdgeS000G013082P04LogP2 q11EdgeS000G013082P04LogP3 q11EdgeS000G013082P04LogP2_exact hBridge19
theorem q11EdgeS000G013082P04LogP4_exact : (q11EdgeS000G013082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P04LogP4 := by
  have hBridge1 : q11EdgeS000G013082P04LogP4 = N3.frac (202735419065591915836896468989639970201732911118248350493121263883846780878044883416148833921) (139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081) := rfl
  have hBridge2 : q11EdgeS000G013082P04LogP3 = N3.frac (1699015034099881886288986018501228313579534753143846179685357491741409) (40558302087753340113309573861971163350693037929035549872175147591468212961) := rfl
  have hBridge3 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt4 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge8 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge10 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge9.trans hBridge8
  have hInt11 : (40558302087753340113309573861971163350693037929035549872175147591468212961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1699015034099881886288986018501228313579534753143846179685357491741409 : Int) * (119325264930924374206369 : Int) * (139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081 : Int) = (202735419065591915836896468989639970201732911118248350493121263883846780878044883416148833921 : Int) * 40558302087753340113309573861971163350693037929035549872175147591468212961 * 3435789819778958497621921 := rfl
  have hBridge15 : (q11EdgeS000G013082P04LogP3 * (q11EdgeS000G013082P04LogY ^ 2)) = N3.frac (202735419065591915836896468989639970201732911118248350493121263883846780878044883416148833921) (139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202735419065591915836896468989639970201732911118248350493121263883846780878044883416148833921 : Int) * 139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081 = (202735419065591915836896468989639970201732911118248350493121263883846780878044883416148833921 : Int) * 139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081 := rfl
  have hBridge19 : (q11EdgeS000G013082P04LogP3 * (q11EdgeS000G013082P04LogY ^ 2)) = q11EdgeS000G013082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 3 q11EdgeS000G013082P04LogP3 q11EdgeS000G013082P04LogP4 q11EdgeS000G013082P04LogP3_exact hBridge19
theorem q11EdgeS000G013082P04LogP5_exact : (q11EdgeS000G013082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P04LogP5 := by
  have hBridge1 : q11EdgeS000G013082P04LogP5 = N3.frac (24191457590883731796605576989927272285609402031023394648670629790856980193896672824735861232018059398444109161442849) (478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601) := rfl
  have hBridge2 : q11EdgeS000G013082P04LogP4 = N3.frac (202735419065591915836896468989639970201732911118248350493121263883846780878044883416148833921) (139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081) := rfl
  have hBridge3 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt4 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge8 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge10 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge9.trans hBridge8
  have hInt11 : (139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202735419065591915836896468989639970201732911118248350493121263883846780878044883416148833921 : Int) * (119325264930924374206369 : Int) * (478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601 : Int) = (24191457590883731796605576989927272285609402031023394648670629790856980193896672824735861232018059398444109161442849 : Int) * 139349801420622604604925703984300114699738212657569487355678012909450670654183933215609982089918081 * 3435789819778958497621921 := rfl
  have hBridge15 : (q11EdgeS000G013082P04LogP4 * (q11EdgeS000G013082P04LogY ^ 2)) = N3.frac (24191457590883731796605576989927272285609402031023394648670629790856980193896672824735861232018059398444109161442849) (478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24191457590883731796605576989927272285609402031023394648670629790856980193896672824735861232018059398444109161442849 : Int) * 478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601 = (24191457590883731796605576989927272285609402031023394648670629790856980193896672824735861232018059398444109161442849 : Int) * 478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601 := rfl
  have hBridge19 : (q11EdgeS000G013082P04LogP4 * (q11EdgeS000G013082P04LogY ^ 2)) = q11EdgeS000G013082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 4 q11EdgeS000G013082P04LogP4 q11EdgeS000G013082P04LogP5 q11EdgeS000G013082P04LogP4_exact hBridge19
theorem q11EdgeS000G013082P04LogP6_exact : (q11EdgeS000G013082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P04LogP6 := by
  have hBridge1 : q11EdgeS000G013082P04LogP6 = N3.frac (2886652086097422808868507819307424037670771874076785805182519079249196848370286083376255287462225997422220163715720372938497505639325305281) (1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521) := rfl
  have hBridge2 : q11EdgeS000G013082P04LogP5 = N3.frac (24191457590883731796605576989927272285609402031023394648670629790856980193896672824735861232018059398444109161442849) (478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601) := rfl
  have hBridge3 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hInt4 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge8 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge10 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge9.trans hBridge8
  have hInt11 : (478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24191457590883731796605576989927272285609402031023394648670629790856980193896672824735861232018059398444109161442849 : Int) * (119325264930924374206369 : Int) * (1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521 : Int) = (2886652086097422808868507819307424037670771874076785805182519079249196848370286083376255287462225997422220163715720372938497505639325305281 : Int) * 478776629109194593501387467737259305976670120705189774001070341094288905613990144470652302262413539760162221900228199853601 * 3435789819778958497621921 := rfl
  have hBridge15 : (q11EdgeS000G013082P04LogP5 * (q11EdgeS000G013082P04LogY ^ 2)) = N3.frac (2886652086097422808868507819307424037670771874076785805182519079249196848370286083376255287462225997422220163715720372938497505639325305281) (1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2886652086097422808868507819307424037670771874076785805182519079249196848370286083376255287462225997422220163715720372938497505639325305281 : Int) * 1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521 = (2886652086097422808868507819307424037670771874076785805182519079249196848370286083376255287462225997422220163715720372938497505639325305281 : Int) * 1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521 := rfl
  have hBridge19 : (q11EdgeS000G013082P04LogP5 * (q11EdgeS000G013082P04LogY ^ 2)) = q11EdgeS000G013082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04LogY ^ 2) 5 q11EdgeS000G013082P04LogP5 q11EdgeS000G013082P04LogP6 q11EdgeS000G013082P04LogP5_exact hBridge19
def q11EdgeS000G013082P04LogPositive : QI := ⟨((1109590970543 : Rat) / 1099511627776), ((277397743009 : Rat) / 274877906944)⟩
theorem q11EdgeS000G013082P04LogPositive_exact : logPos q11EdgeS000G013082P04LogArgument q11EdgeS000G013082P04LogK = q11EdgeS000G013082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082P04LogArgument q11EdgeS000G013082P04LogK q11EdgeS000G013082P04LogDown q11EdgeS000G013082P04LogUp q11EdgeS000G013082P04LogY q11EdgeS000G013082P04LogH0 q11EdgeS000G013082P04LogP6 q11EdgeS000G013082P04LogPositive
    q11EdgeS000G013082P04LogDown_exact q11EdgeS000G013082P04LogUp_exact q11EdgeS000G013082P04LogY_exact q11EdgeS000G013082P04LogH0_exact q11EdgeS000G013082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P04LogDown = N3.frac (754076735313) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082P04LogUp = N3.frac (377038367657) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G013082P04LogY = N3.frac (-345434892463) (1853588363089) := rfl
  have hBridge7 : q11EdgeS000G013082P04LogH0 = N3.frac (1678576708718260130270099721466146093847446283110799149667550522408212956754378822433659953918414563436916416553177882036055788) (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465) := rfl
  have hBridge8 : q11EdgeS000G013082P04LogP6 = N3.frac (2886652086097422808868507819307424037670771874076785805182519079249196848370286083376255287462225997422220163715720372938497505639325305281) (1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754076735313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754076735312 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853588363089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853588363088 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345434892463 : Int) * 1 < (0 : Int) * 1853588363089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345434892462 rfl
  have hBridge16 : q11EdgeS000G013082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G013082P04LogY) = N3.frac (345434892463) (1853588363089) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345434892463) (1853588363089))
  have hInt18 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345434892463 : Int) * (1678576708718260130270099721466146093847446283110799149667550522408212956754378822433659953918414563436916416553177882036055788 : Int) * (3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385 : Int) = (-579838964866988662664312268428944428623240112733547957379402156908700514504452118031735898133317070196284314036366314802035030616448725844 : Int) * 1853588363089 * 1658961019863359266482307575709603495209161968243482566913708731891711057952475850590810227339262915268962098884290712492727465 := rfl
  have hBridge22 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogH0) = N3.frac (-579838964866988662664312268428944428623240112733547957379402156908700514504452118031735898133317070196284314036366314802035030616448725844) (3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-579838964866988662664312268428944428623240112733547957379402156908700514504452118031735898133317070196284314036366314802035030616448725844 : Int) * (3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385 : Int) = (-1159677929733977325328624536857888857246480225467095914758804313817401029008904236063471796266634140392568628072732629604070061232897451688 : Int) * 1 * 3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogH0)) = N3.frac (-1159677929733977325328624536857888857246480225467095914758804313817401029008904236063471796266634140392568628072732629604070061232897451688) (3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3049108126934588724045649418883650303739907858790643292689780878311034648039076555668299457206232293281578889137355770041184283411907773204715342628057524612369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345434892463 : Int) * (2886652086097422808868507819307424037670771874076785805182519079249196848370286083376255287462225997422220163715720372938497505639325305281 : Int) * (3049108126934588724045649418883650303739907858790643292689780878311034648039076555668299457206232293281578889137355770041184283411907773204715342628057524612369 : Int) = (997150352939157865322936401269734657590344343319919482017908346227892088095908290015622197192149189594147537459850121528588141173314072893616880997103 : Int) * 1853588363089 * 1644975868241456947349296533412452650505876947445866245097428237629350899679803571143156199980141648894968964792591078742461698009607477278848387521 := rfl
  have hBridge32 : ((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) = N3.frac (997150352939157865322936401269734657590344343319919482017908346227892088095908290015622197192149189594147537459850121528588141173314072893616880997103) (3049108126934588724045649418883650303739907858790643292689780878311034648039076555668299457206232293281578889137355770041184283411907773204715342628057524612369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853588363089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345434892463 : Int) * (-345434892463 : Int) * (3435789819778958497621921 : Int) = (119325264930924374206369 : Int) * 1853588363089 * 1853588363089 := rfl
  have hBridge37 : (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) = N3.frac (119325264930924374206369) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G013082P04LogY ^ 2) = (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogY) := pow_two q11EdgeS000G013082P04LogY
  have hBridge39 : (q11EdgeS000G013082P04LogY ^ 2) = N3.frac (119325264930924374206369) (3435789819778958497621921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3435789819778958497621921 - (119325264930924374206369 : Int) * 1) * (3435789819778958497621921 : Int) = (3316464554848034123415552 : Int) * 1 * 3435789819778958497621921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2)) = N3.frac (3316464554848034123415552) (3435789819778958497621921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3049108126934588724045649418883650303739907858790643292689780878311034648039076555668299457206232293281578889137355770041184283411907773204715342628057524612369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3435789819778958497621921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2943212349214136735808158797227861924388373875123836946585786256801085391199637447138365688722527357203108310474536779601841047155640755141094285153102282620928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316464554848034123415552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (997150352939157865322936401269734657590344343319919482017908346227892088095908290015622197192149189594147537459850121528588141173314072893616880997103 : Int) * 3435789819778958497621921 * (2943212349214136735808158797227861924388373875123836946585786256801085391199637447138365688722527357203108310474536779601841047155640755141094285153102282620928 : Int) = (997150352939157865322936401269734657590344343319919482017908346227892088095908290015622197192149189594147537459850121528588141173314072893616880997103 : Int) * 3049108126934588724045649418883650303739907858790643292689780878311034648039076555668299457206232293281578889137355770041184283411907773204715342628057524612369 * (3316464554848034123415552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) / ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2))) = N3.frac (997150352939157865322936401269734657590344343319919482017908346227892088095908290015622197192149189594147537459850121528588141173314072893616880997103) (2943212349214136735808158797227861924388373875123836946585786256801085391199637447138365688722527357203108310474536779601841047155640755141094285153102282620928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2943212349214136735808158797227861924388373875123836946585786256801085391199637447138365688722527357203108310474536779601841047155640755141094285153102282620928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1471606174607068367904079398613930962194186937561918473292893128400542695599818723569182844361263678601554155237268389800920523577820377570547142576551141310464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (997150352939157865322936401269734657590344343319919482017908346227892088095908290015622197192149189594147537459850121528588141173314072893616880997103 : Int) * (1471606174607068367904079398613930962194186937561918473292893128400542695599818723569182844361263678601554155237268389800920523577820377570547142576551141310464 : Int) = (997150352939157865322936401269734657590344343319919482017908346227892088095908290015622197192149189594147537459850121528588141173314072893616880997103 : Int) * 1 * 2943212349214136735808158797227861924388373875123836946585786256801085391199637447138365688722527357203108310474536779601841047155640755141094285153102282620928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) / ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2)))) = N3.frac (997150352939157865322936401269734657590344343319919482017908346227892088095908290015622197192149189594147537459850121528588141173314072893616880997103) (1471606174607068367904079398613930962194186937561918473292893128400542695599818723569182844361263678601554155237268389800920523577820377570547142576551141310464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G013082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G013082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G013082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G013082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((377038367657 : Int) * 1099511627776 - (754076735313 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G013082P04LogUp - q11EdgeS000G013082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754076735313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754076735313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754076735313 : Int) = (1 : Int) * 1099511627776 * (754076735313 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G013082P04LogUp - q11EdgeS000G013082P04LogDown) / q11EdgeS000G013082P04LogDown) = N3.frac (1) (754076735313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1471606174607068367904079398613930962194186937561918473292893128400542695599818723569182844361263678601554155237268389800920523577820377570547142576551141310464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1159677929733977325328624536857888857246480225467095914758804313817401029008904236063471796266634140392568628072732629604070061232897451688 : Int) * 1471606174607068367904079398613930962194186937561918473292893128400542695599818723569182844361263678601554155237268389800920523577820377570547142576551141310464 - (997150352939157865322936401269734657590344343319919482017908346227892088095908290015622197192149189594147537459850121528588141173314072893616880997103 : Int) * 3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385) * (154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720 : Int) = (-58273193271402073505254382609023692917186370035628764804093064797946602952076605057271355329288529336767651109014131774716006495413353589040500054263423284511751 : Int) * 3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385 * 1471606174607068367904079398613930962194186937561918473292893128400542695599818723569182844361263678601554155237268389800920523577820377570547142576551141310464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) / ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2))))) = N3.frac (-58273193271402073505254382609023692917186370035628764804093064797946602952076605057271355329288529336767651109014131774716006495413353589040500054263423284511751) (154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G013082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14736046632169931281082948384710574248351061672592300386023881767469118408010574910618228784364002824131315832129781811628022668425668682566399571470057472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-58273193271402073505254382609023692917186370035628764804093064797946602952076605057271355329288529336767651109014131774716006495413353589040500054263423284511751 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720) * (14736046632169931281082948384710574248351061672592300386023881767469118408010574910618228784364002824131315832129781811628022668425668682566399571470057472000000000000000000000 : Int) = (14871133575585564720859103142297360906538358662110435392026769168518351125569975067191286173964967664518580866752211087450718794191832021023830256775362682526399669597604143273 : Int) * 154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) / ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2))))) + ((q11EdgeS000G013082P04LogK : Rat) * L2.lo)) = N3.frac (14871133575585564720859103142297360906538358662110435392026769168518351125569975067191286173964967664518580866752211087450718794191832021023830256775362682526399669597604143273) (14736046632169931281082948384710574248351061672592300386023881767469118408010574910618228784364002824131315832129781811628022668425668682566399571470057472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1471606174607068367904079398613930962194186937561918473292893128400542695599818723569182844361263678601554155237268389800920523577820377570547142576551141310464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1159677929733977325328624536857888857246480225467095914758804313817401029008904236063471796266634140392568628072732629604070061232897451688 : Int) * 1471606174607068367904079398613930962194186937561918473292893128400542695599818723569182844361263678601554155237268389800920523577820377570547142576551141310464 + (997150352939157865322936401269734657590344343319919482017908346227892088095908290015622197192149189594147537459850121528588141173314072893616880997103 : Int) * 3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385) * (154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720 : Int) = (-58273193062000499388031230891207048650542091941656452706909973574185850244219266557130614426007867926416321294243148908147480974409843942644544746603878275120121 : Int) * 3075030841236982117207660242438987880301983586391910251798289279061282670317490127851422862840024302973197561038914174986200224666342539385 * 1471606174607068367904079398613930962194186937561918473292893128400542695599818723569182844361263678601554155237268389800920523577820377570547142576551141310464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) / ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2))))) = N3.frac (-58273193062000499388031230891207048650542091941656452706909973574185850244219266557130614426007867926416321294243148908147480974409843942644544746603878275120121) (154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754076735313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14047149848522016239084394259496613730035420767636494517795798043823362094361905997705836241630244204833016936355743720826968634151921785900677270048897257963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-58273193062000499388031230891207048650542091941656452706909973574185850244219266557130614426007867926416321294243148908147480974409843942644544746603878275120121 : Int) * 754076735313 + (1 : Int) * 154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720) * (14047149848522016239084394259496613730035420767636494517795798043823362094361905997705836241630244204833016936355743720826968634151921785900677270048897257963520 : Int) = (-5297563005617780758880470704528129506341399816400521762228645511903215922607080428487911264462441280884134238299539926928903065760571834392699951112971883192971 : Int) * 154518648333742178629928336854462751030389628444001439695753778482056983037980965974764198657932686253163186299913180929096654975671139644907449970537869837598720 * 754076735313 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) / ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2))))) + ((q11EdgeS000G013082P04LogUp - q11EdgeS000G013082P04LogDown) / q11EdgeS000G013082P04LogDown)) = N3.frac (-5297563005617780758880470704528129506341399816400521762228645511903215922607080428487911264462441280884134238299539926928903065760571834392699951112971883192971) (14047149848522016239084394259496613730035420767636494517795798043823362094361905997705836241630244204833016936355743720826968634151921785900677270048897257963520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G013082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14047149848522016239084394259496613730035420767636494517795798043823362094361905997705836241630244204833016936355743720826968634151921785900677270048897257963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1339640602924539207371177125882779477122823788417481853274898342497192582546415900965293525851272984011937802920889255602547515311424425687854506497277952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5297563005617780758880470704528129506341399816400521762228645511903215922607080428487911264462441280884134238299539926928903065760571834392699951112971883192971 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14047149848522016239084394259496613730035420767636494517795798043823362094361905997705836241630244204833016936355743720826968634151921785900677270048897257963520) * (1339640602924539207371177125882779477122823788417481853274898342497192582546415900965293525851272984011937802920889255602547515311424425687854506497277952000000000000000000000 : Int) = (1351921235961381533234975914705950371170342952153839370883051772554416796781772697287647475310174218237565278091350233627246928197963318437661537302683933003225374216780656997 : Int) * 14047149848522016239084394259496613730035420767636494517795798043823362094361905997705836241630244204833016936355743720826968634151921785900677270048897257963520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) / ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2))))) + ((q11EdgeS000G013082P04LogUp - q11EdgeS000G013082P04LogDown) / q11EdgeS000G013082P04LogDown)) + ((q11EdgeS000G013082P04LogK : Rat) * L2.hi)) = N3.frac (1351921235961381533234975914705950371170342952153839370883051772554416796781772697287647475310174218237565278091350233627246928197963318437661537302683933003225374216780656997) (1339640602924539207371177125882779477122823788417481853274898342497192582546415900965293525851272984011937802920889255602547515311424425687854506497277952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14736046632169931281082948384710574248351061672592300386023881767469118408010574910618228784364002824131315832129781811628022668425668682566399571470057472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109590970543 : Int) * 14736046632169931281082948384710574248351061672592300386023881767469118408010574910618228784364002824131315832129781811628022668425668682566399571470057472000000000000000000000 ≤ (14871133575585564720859103142297360906538358662110435392026769168518351125569975067191286173964967664518580866752211087450718794191832021023830256775362682526399669597604143273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10070822321547522855867624194220495284214905286201137101480961077924181038940080509191752193770253147666308110928432028654764496859975164798712216898565516010310479778150350848 rfl
  have hInt115 : (14871133575585564720859103142297360906538358662110435392026769168518351125569975067191286173964967664518580866752211087450718794191832021023830256775362682526399669597604143273 : Int) * 1099511627776 < ((1109590970543 : Int)+1) * 14736046632169931281082948384710574248351061672592300386023881767469118408010574910618228784364002824131315832129781811628022668425668682566399571470057472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4665224310622408425215324190490078964136156386391163284542920689544937369070494401426476590593749676465007721201349782973258171565693517767687354571491955989689520221849649151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) / ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2))))) + ((q11EdgeS000G013082P04LogK : Rat) * L2.lo))) = N3.frac (1109590970543) 1099511627776 := root129_rdn_cert (1109590970543 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1339640602924539207371177125882779477122823788417481853274898342497192582546415900965293525851272984011937802920889255602547515311424425687854506497277952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109590972036 : Int)-1) * 1339640602924539207371177125882779477122823788417481853274898342497192582546415900965293525851272984011937802920889255602547515311424425687854506497277952000000000000000000000 < (1351921235961381533234975914705950371170342952153839370883051772554416796781772697287647475310174218237565278091350233627246928197963318437661537302683933003225374216780656997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247475019522146924063191510312069024662347885392333054518666841613101584115037527540034016592583998326834470593895711760968383903764704650689748763987143279241269122193948671 rfl
  have hInt119 : (1351921235961381533234975914705950371170342952153839370883051772554416796781772697287647475310174218237565278091350233627246928197963318437661537302683933003225374216780656997 : Int) * 1099511627776 ≤ (1109590972036 : Int) * 1339640602924539207371177125882779477122823788417481853274898342497192582546415900965293525851272984011937802920889255602547515311424425687854506497277952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1092165583402392283307985615570710452460475903025148798756231500884090998431378373425259509258688985685103332326993543841579131407659721037164757733290808720758730877806051328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) / ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2))))) + ((q11EdgeS000G013082P04LogUp - q11EdgeS000G013082P04LogDown) / q11EdgeS000G013082P04LogDown)) + ((q11EdgeS000G013082P04LogK : Rat) * L2.hi))) = N3.frac (1109590972036) 1099511627776 := root129_rup_cert (1109590972036 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G013082P04LogPositive.lo = N3.frac (1109590970543) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G013082P04LogPositive.hi = N3.frac (277397743009) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109590970543 : Int) * 1099511627776 = (1109590970543 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) / ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2))))) + ((q11EdgeS000G013082P04LogK : Rat) * L2.lo))) = q11EdgeS000G013082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109590972036 : Int) * 274877906944 = (277397743009 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G013082P04LogY * q11EdgeS000G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P04LogY) * q11EdgeS000G013082P04LogP6) / ((1 : Rat) - (q11EdgeS000G013082P04LogY ^ 2))))) + ((q11EdgeS000G013082P04LogUp - q11EdgeS000G013082P04LogDown) / q11EdgeS000G013082P04LogDown)) + ((q11EdgeS000G013082P04LogK : Rat) * L2.hi))) = q11EdgeS000G013082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G013082P04LogValue : QI := ⟨((1109590970543 : Rat) / 1099511627776), ((277397743009 : Rat) / 274877906944)⟩
theorem q11EdgeS000G013082P04LogValue_exact : logI q11EdgeS000G013082P04LogArgument = q11EdgeS000G013082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082P04LogArgument q11EdgeS000G013082P04LogK q11EdgeS000G013082P04LogPositive q11EdgeS000G013082P04LogValue q11EdgeS000G013082P04LogK_exact q11EdgeS000G013082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P04LogArgument = N3.frac (428734920867611875150233274917001465561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (428734920867611875150233274917001465561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428734920867611875150233274917001465560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P04LogPositive.lo = N3.frac (1109590970543) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G013082P04LogPositive.hi = N3.frac (277397743009) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G013082P04LogValue.lo = N3.frac (1109590970543) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G013082P04LogValue.hi = N3.frac (277397743009) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109590970543 : Int) * 1099511627776 = (1109590970543 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G013082P04LogPositive.lo = q11EdgeS000G013082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (277397743009 : Int) * 274877906944 = (277397743009 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G013082P04LogPositive.hi = q11EdgeS000G013082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082P04AtanMagnitude : Rat := ((20703793499743138331 : Rat) / 296404432500000000)
def q11EdgeS000G013082P04AtanReduced : Rat := ((296404432500000000 : Rat) / 20703793499743138331)
def q11EdgeS000G013082P04AtanRatio : Rat := ((296404432500000000 : Rat) / 20703793499743138331)
def q11EdgeS000G013082P04AtanDown : Rat := ((3935270607 : Rat) / 274877906944)
def q11EdgeS000G013082P04AtanUp : Rat := ((15741082429 : Rat) / 1099511627776)
def q11EdgeS000G013082P04AtanIndex : Nat := 0
theorem q11EdgeS000G013082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082P04AtanArgument = q11EdgeS000G013082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082P04AtanArgument = N3.frac (20703793499743138331) (296404432500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (0 : Int) * 296404432500000000 ≤ (20703793499743138331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20703793499743138331 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082P04AtanMagnitude = N3.frac (20703793499743138331) (296404432500000000) := rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20703793499743138331 : Int) * 296404432500000000 = (20703793499743138331 : Int) * 296404432500000000 := rfl
  have hBridge11 : q11EdgeS000G013082P04AtanArgument = q11EdgeS000G013082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082P04AtanMagnitude = q11EdgeS000G013082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G013082P04AtanMagnitude = N3.frac (20703793499743138331) (296404432500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (1 : Int) * 296404432500000000 < (20703793499743138331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20407389067243138330 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20703793499743138331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20703793499743138331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 296404432500000000 * (20703793499743138331 : Int) = (296404432500000000 : Int) * 1 * (20703793499743138331 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082P04AtanMagnitude) = N3.frac (296404432500000000) (20703793499743138331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082P04AtanReduced = N3.frac (296404432500000000) (20703793499743138331) := rfl
  have hInt14 : (20703793499743138331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20703793499743138331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296404432500000000 : Int) * 20703793499743138331 = (296404432500000000 : Int) * 20703793499743138331 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082P04AtanMagnitude) = q11EdgeS000G013082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082P04AtanIndex_exact : atIdx q11EdgeS000G013082P04AtanReduced = q11EdgeS000G013082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G013082P04AtanReduced = N3.frac (296404432500000000) (20703793499743138331) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (20703793499743138331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20703793499743138330 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (296404432500000000 : Int) * 8 < (1 : Int) * 20703793499743138331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18332558039743138330 rfl
  have hBridge13 : q11EdgeS000G013082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082P04AtanIndex]
theorem q11EdgeS000G013082P04AtanRatio_exact : (q11EdgeS000G013082P04AtanReduced - (q11EdgeS000G013082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082P04AtanReduced * ((q11EdgeS000G013082P04AtanIndex : Rat) / 4)) = q11EdgeS000G013082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G013082P04AtanReduced = N3.frac (296404432500000000) (20703793499743138331) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20703793499743138331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20703793499743138331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((296404432500000000 : Int) * 1 - (0 : Int) * 20703793499743138331) * (20703793499743138331 : Int) = (296404432500000000 : Int) * 20703793499743138331 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082P04AtanReduced - ((q11EdgeS000G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (296404432500000000) (20703793499743138331) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20703793499743138331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296404432500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20703793499743138331 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082P04AtanReduced * ((q11EdgeS000G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082P04AtanReduced * ((q11EdgeS000G013082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20703793499743138331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20703793499743138331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (296404432500000000 : Int) * 1 * (20703793499743138331 : Int) = (296404432500000000 : Int) * 20703793499743138331 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P04AtanReduced - ((q11EdgeS000G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P04AtanReduced * ((q11EdgeS000G013082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (296404432500000000) (20703793499743138331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082P04AtanRatio = N3.frac (296404432500000000) (20703793499743138331) := rfl
  have hInt35 : (20703793499743138331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20703793499743138331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (296404432500000000 : Int) * 20703793499743138331 = (296404432500000000 : Int) * 20703793499743138331 := rfl
  have hBridge38 : ((q11EdgeS000G013082P04AtanReduced - ((q11EdgeS000G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P04AtanReduced * ((q11EdgeS000G013082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082P04AtanDown_exact : rdn q11EdgeS000G013082P04AtanRatio = q11EdgeS000G013082P04AtanDown := by
  have hBridge1 : q11EdgeS000G013082P04AtanRatio = N3.frac (296404432500000000) (20703793499743138331) := rfl
  have hInt2 : 0 < (20703793499743138331 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15741082428 : Int) * 20703793499743138331 ≤ (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6349179824322652332 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 < ((15741082428 : Int)+1) * 20703793499743138331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14354613675420485998 rfl
  have hBridge5 : (rdn q11EdgeS000G013082P04AtanRatio) = N3.frac (15741082428) 1099511627776 := root129_rdn_cert (15741082428 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15741082428 : Int) * 274877906944 = (3935270607 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082P04AtanRatio) = q11EdgeS000G013082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082P04AtanUp_exact : rup q11EdgeS000G013082P04AtanRatio = q11EdgeS000G013082P04AtanUp := by
  have hBridge1 : q11EdgeS000G013082P04AtanRatio = N3.frac (296404432500000000) (20703793499743138331) := rfl
  have hInt2 : 0 < (20703793499743138331 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15741082429 : Int)-1) * 20703793499743138331 < (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6349179824322652331 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 ≤ (15741082429 : Int) * 20703793499743138331 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14354613675420485999 rfl
  have hBridge5 : (rup q11EdgeS000G013082P04AtanRatio) = N3.frac (15741082429) 1099511627776 := root129_rup_cert (15741082429 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P04AtanUp = N3.frac (15741082429) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15741082429 : Int) * 1099511627776 = (15741082429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082P04AtanRatio) = q11EdgeS000G013082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082P04AtanH0 : Rat := ((948046007074521457221058794408256154353221176737947608695274283712018018715803238525256873091495640993796604083630397 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G013082P04AtanH1 : Rat := ((12546598718339755990308747326436087713741016741066879940272937404828414180112669226707049808361 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G013082P04AtanH2 : Rat := ((33209792438869540361222392699051421899543478522420099565131574843662717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G013082P04AtanH3 : Rat := ((62788889166419035685027718499432595933144185671 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G013082P04AtanH4 : Rat := ((830997123792304694274455 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G013082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P04AtanP1 : Rat := ((15486354750318148449 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G013082P04AtanP2 : Rat := ((239827183452701481988853783935601105601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G013082P04AtanP3 : Rat := ((3714048841718165642373640685261325142476190562379643362849 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G013082P04AtanP4 : Rat := ((57517077922855731535562712595236240073979768231376665342412105967813553571201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G013082P04AtanP5 : Rat := ((890729872915035960762655100760921239196224109722007428884816052925633237894231595544606009217249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G013082P04AtanP6 : Rat := ((13794158798668047824923443241976484824431357235719367633010120768767313717309805594241185915889399545231297473396801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G013082P04AtanH6_exact : hsum (-q11EdgeS000G013082P04AtanDown ^ 2) 6 0 = q11EdgeS000G013082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge8 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (-15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082P04AtanH5_exact : hsum (-q11EdgeS000G013082P04AtanDown ^ 2) 5 1 = q11EdgeS000G013082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge8 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (-15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15486354750318148449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH6)) = q11EdgeS000G013082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P04AtanDown ^ 2) 5 0 q11EdgeS000G013082P04AtanH6 q11EdgeS000G013082P04AtanH5 q11EdgeS000G013082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8acd646874eeb16e : q11EdgeS000G013082P04AtanH4 = N3.frac (830997123792304694274455) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanH4_exact : hsum (-q11EdgeS000G013082P04AtanDown ^ 2) 4 2 = q11EdgeS000G013082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge8 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (-15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P04AtanH4 = N3.frac (830997123792304694274455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8acd646874eeb16e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15486354750318148449 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-15486354750318148449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH5) = N3.frac (-15486354750318148449) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-15486354750318148449 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830997123792304694274455 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH5)) = N3.frac (830997123792304694274455) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830997123792304694274455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830997123792304694274455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH5)) = q11EdgeS000G013082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P04AtanDown ^ 2) 4 1 q11EdgeS000G013082P04AtanH5 q11EdgeS000G013082P04AtanH4 q11EdgeS000G013082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d361cd389a60218 : q11EdgeS000G013082P04AtanH3 = N3.frac (62788889166419035685027718499432595933144185671) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanH3_exact : hsum (-q11EdgeS000G013082P04AtanDown ^ 2) 3 3 = q11EdgeS000G013082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge8 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (-15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P04AtanH3 = N3.frac (62788889166419035685027718499432595933144185671) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0d361cd389a60218
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P04AtanH4 = N3.frac (830997123792304694274455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8acd646874eeb16e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15486354750318148449 : Int) * (830997123792304694274455 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-1429901806171297362409165192170009670952255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH4) = N3.frac (-1429901806171297362409165192170009670952255) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-1429901806171297362409165192170009670952255 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62788889166419035685027718499432595933144185671 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH4)) = N3.frac (62788889166419035685027718499432595933144185671) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62788889166419035685027718499432595933144185671 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62788889166419035685027718499432595933144185671 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH4)) = q11EdgeS000G013082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P04AtanDown ^ 2) 3 2 q11EdgeS000G013082P04AtanH4 q11EdgeS000G013082P04AtanH3 q11EdgeS000G013082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1e4aa60623b985fc : q11EdgeS000G013082P04AtanH2 = N3.frac (33209792438869540361222392699051421899543478522420099565131574843662717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanH2_exact : hsum (-q11EdgeS000G013082P04AtanDown ^ 2) 2 4 = q11EdgeS000G013082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge8 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (-15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P04AtanH2 = N3.frac (33209792438869540361222392699051421899543478522420099565131574843662717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1e4aa60623b985fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P04AtanH3 = N3.frac (62788889166419035685027718499432595933144185671) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0d361cd389a60218
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15486354750318148449 : Int) * (62788889166419035685027718499432595933144185671 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-972371012009573161473977631352618075496681229977146317614596674279 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH3) = N3.frac (-972371012009573161473977631352618075496681229977146317614596674279) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-972371012009573161473977631352618075496681229977146317614596674279 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33209792438869540361222392699051421899543478522420099565131574843662717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH3)) = N3.frac (33209792438869540361222392699051421899543478522420099565131574843662717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33209792438869540361222392699051421899543478522420099565131574843662717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33209792438869540361222392699051421899543478522420099565131574843662717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH3)) = q11EdgeS000G013082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P04AtanDown ^ 2) 2 3 q11EdgeS000G013082P04AtanH3 q11EdgeS000G013082P04AtanH2 q11EdgeS000G013082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8370705472f364e3 : q11EdgeS000G013082P04AtanH1 = N3.frac (12546598718339755990308747326436087713741016741066879940272937404828414180112669226707049808361) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanH1_exact : hsum (-q11EdgeS000G013082P04AtanDown ^ 2) 1 5 = q11EdgeS000G013082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge8 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (-15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P04AtanH1 = N3.frac (12546598718339755990308747326436087713741016741066879940272937404828414180112669226707049808361) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8370705472f364e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P04AtanH2 = N3.frac (33209792438869540361222392699051421899543478522420099565131574843662717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1e4aa60623b985fc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15486354750318148449 : Int) * (33209792438869540361222392699051421899543478522420099565131574843662717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-514298626892767034959371388560586112009521305095787881895921064858208809828294460892675933 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH2) = N3.frac (-514298626892767034959371388560586112009521305095787881895921064858208809828294460892675933) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-514298626892767034959371388560586112009521305095787881895921064858208809828294460892675933 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12546598718339755990308747326436087713741016741066879940272937404828414180112669226707049808361 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH2)) = N3.frac (12546598718339755990308747326436087713741016741066879940272937404828414180112669226707049808361) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12546598718339755990308747326436087713741016741066879940272937404828414180112669226707049808361 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12546598718339755990308747326436087713741016741066879940272937404828414180112669226707049808361 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH2)) = q11EdgeS000G013082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P04AtanDown ^ 2) 1 4 q11EdgeS000G013082P04AtanH2 q11EdgeS000G013082P04AtanH1 q11EdgeS000G013082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_55dd376c9d1c5bfd : q11EdgeS000G013082P04AtanH0 = N3.frac (948046007074521457221058794408256154353221176737947608695274283712018018715803238525256873091495640993796604083630397) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanH0_exact : hsum (-q11EdgeS000G013082P04AtanDown ^ 2) 0 6 = q11EdgeS000G013082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge8 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (-15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P04AtanH0 = N3.frac (948046007074521457221058794408256154353221176737947608695274283712018018715803238525256873091495640993796604083630397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_55dd376c9d1c5bfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P04AtanH1 = N3.frac (12546598718339755990308747326436087713741016741066879940272937404828414180112669226707049808361) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8370705472f364e3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15486354750318148449 : Int) * (12546598718339755990308747326436087713741016741066879940272937404828414180112669226707049808361 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-64767026220698824405608001449552831510049457627201752231526327644661410848391811898908666672641613112881933127363 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH1) = N3.frac (-64767026220698824405608001449552831510049457627201752231526327644661410848391811898908666672641613112881933127363) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-64767026220698824405608001449552831510049457627201752231526327644661410848391811898908666672641613112881933127363 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948046007074521457221058794408256154353221176737947608695274283712018018715803238525256873091495640993796604083630397 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH1)) = N3.frac (948046007074521457221058794408256154353221176737947608695274283712018018715803238525256873091495640993796604083630397) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948046007074521457221058794408256154353221176737947608695274283712018018715803238525256873091495640993796604083630397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948046007074521457221058794408256154353221176737947608695274283712018018715803238525256873091495640993796604083630397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P04AtanDown ^ 2)) * q11EdgeS000G013082P04AtanH1)) = q11EdgeS000G013082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P04AtanDown ^ 2) 0 5 q11EdgeS000G013082P04AtanH1 q11EdgeS000G013082P04AtanH0 q11EdgeS000G013082P04AtanH1_exact hBridge33
theorem q11EdgeS000G013082P04AtanP0_exact : (q11EdgeS000G013082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G013082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5cac1933f0165f40 : q11EdgeS000G013082P04AtanP1 = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanP1_exact : (q11EdgeS000G013082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G013082P04AtanP1 = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5cac1933f0165f40
  have hBridge2 : q11EdgeS000G013082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge10 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15486354750318148449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P04AtanP0 * (q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15486354750318148449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (15486354750318148449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P04AtanP0 * (q11EdgeS000G013082P04AtanDown ^ 2)) = q11EdgeS000G013082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04AtanDown ^ 2) 0 q11EdgeS000G013082P04AtanP0 q11EdgeS000G013082P04AtanP1 q11EdgeS000G013082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_77525eb4f08802fe : q11EdgeS000G013082P04AtanP2 = N3.frac (239827183452701481988853783935601105601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanP2_exact : (q11EdgeS000G013082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G013082P04AtanP2 = N3.frac (239827183452701481988853783935601105601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_77525eb4f08802fe
  have hBridge2 : q11EdgeS000G013082P04AtanP1 = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5cac1933f0165f40
  have hBridge3 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge10 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15486354750318148449 : Int) * (15486354750318148449 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (239827183452701481988853783935601105601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P04AtanP1 * (q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (239827183452701481988853783935601105601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239827183452701481988853783935601105601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (239827183452701481988853783935601105601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P04AtanP1 * (q11EdgeS000G013082P04AtanDown ^ 2)) = q11EdgeS000G013082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04AtanDown ^ 2) 1 q11EdgeS000G013082P04AtanP1 q11EdgeS000G013082P04AtanP2 q11EdgeS000G013082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b1722d1414680979 : q11EdgeS000G013082P04AtanP3 = N3.frac (3714048841718165642373640685261325142476190562379643362849) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanP3_exact : (q11EdgeS000G013082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G013082P04AtanP3 = N3.frac (3714048841718165642373640685261325142476190562379643362849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b1722d1414680979
  have hBridge2 : q11EdgeS000G013082P04AtanP2 = N3.frac (239827183452701481988853783935601105601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_77525eb4f08802fe
  have hBridge3 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge10 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (239827183452701481988853783935601105601 : Int) * (15486354750318148449 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3714048841718165642373640685261325142476190562379643362849 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P04AtanP2 * (q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (3714048841718165642373640685261325142476190562379643362849) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3714048841718165642373640685261325142476190562379643362849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3714048841718165642373640685261325142476190562379643362849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P04AtanP2 * (q11EdgeS000G013082P04AtanDown ^ 2)) = q11EdgeS000G013082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04AtanDown ^ 2) 2 q11EdgeS000G013082P04AtanP2 q11EdgeS000G013082P04AtanP3 q11EdgeS000G013082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_36357a16b88a2f2c : q11EdgeS000G013082P04AtanP4 = N3.frac (57517077922855731535562712595236240073979768231376665342412105967813553571201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanP4_exact : (q11EdgeS000G013082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G013082P04AtanP4 = N3.frac (57517077922855731535562712595236240073979768231376665342412105967813553571201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_36357a16b88a2f2c
  have hBridge2 : q11EdgeS000G013082P04AtanP3 = N3.frac (3714048841718165642373640685261325142476190562379643362849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b1722d1414680979
  have hBridge3 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge10 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3714048841718165642373640685261325142476190562379643362849 : Int) * (15486354750318148449 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (57517077922855731535562712595236240073979768231376665342412105967813553571201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P04AtanP3 * (q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (57517077922855731535562712595236240073979768231376665342412105967813553571201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57517077922855731535562712595236240073979768231376665342412105967813553571201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (57517077922855731535562712595236240073979768231376665342412105967813553571201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P04AtanP3 * (q11EdgeS000G013082P04AtanDown ^ 2)) = q11EdgeS000G013082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04AtanDown ^ 2) 3 q11EdgeS000G013082P04AtanP3 q11EdgeS000G013082P04AtanP4 q11EdgeS000G013082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_376b4cb4740fe4cd : q11EdgeS000G013082P04AtanP5 = N3.frac (890729872915035960762655100760921239196224109722007428884816052925633237894231595544606009217249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanP5_exact : (q11EdgeS000G013082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G013082P04AtanP5 = N3.frac (890729872915035960762655100760921239196224109722007428884816052925633237894231595544606009217249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_376b4cb4740fe4cd
  have hBridge2 : q11EdgeS000G013082P04AtanP4 = N3.frac (57517077922855731535562712595236240073979768231376665342412105967813553571201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_36357a16b88a2f2c
  have hBridge3 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge10 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57517077922855731535562712595236240073979768231376665342412105967813553571201 : Int) * (15486354750318148449 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (890729872915035960762655100760921239196224109722007428884816052925633237894231595544606009217249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P04AtanP4 * (q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (890729872915035960762655100760921239196224109722007428884816052925633237894231595544606009217249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (890729872915035960762655100760921239196224109722007428884816052925633237894231595544606009217249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (890729872915035960762655100760921239196224109722007428884816052925633237894231595544606009217249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P04AtanP4 * (q11EdgeS000G013082P04AtanDown ^ 2)) = q11EdgeS000G013082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04AtanDown ^ 2) 4 q11EdgeS000G013082P04AtanP4 q11EdgeS000G013082P04AtanP5 q11EdgeS000G013082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eeae9255d4a14f62 : q11EdgeS000G013082P04AtanP6 = N3.frac (13794158798668047824923443241976484824431357235719367633010120768767313717309805594241185915889399545231297473396801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanP6_exact : (q11EdgeS000G013082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G013082P04AtanP6 = N3.frac (13794158798668047824923443241976484824431357235719367633010120768767313717309805594241185915889399545231297473396801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_eeae9255d4a14f62
  have hBridge2 : q11EdgeS000G013082P04AtanP5 = N3.frac (890729872915035960762655100760921239196224109722007428884816052925633237894231595544606009217249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_376b4cb4740fe4cd
  have hBridge3 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3935270607 : Int) * (3935270607 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15486354750318148449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P04AtanDown ^ 2) = (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanDown) := pow_two q11EdgeS000G013082P04AtanDown
  have hBridge10 : (q11EdgeS000G013082P04AtanDown ^ 2) = N3.frac (15486354750318148449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (890729872915035960762655100760921239196224109722007428884816052925633237894231595544606009217249 : Int) * (15486354750318148449 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (13794158798668047824923443241976484824431357235719367633010120768767313717309805594241185915889399545231297473396801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P04AtanP5 * (q11EdgeS000G013082P04AtanDown ^ 2)) = N3.frac (13794158798668047824923443241976484824431357235719367633010120768767313717309805594241185915889399545231297473396801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13794158798668047824923443241976484824431357235719367633010120768767313717309805594241185915889399545231297473396801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (13794158798668047824923443241976484824431357235719367633010120768767313717309805594241185915889399545231297473396801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P04AtanP5 * (q11EdgeS000G013082P04AtanDown ^ 2)) = q11EdgeS000G013082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P04AtanDown ^ 2) 5 q11EdgeS000G013082P04AtanP5 q11EdgeS000G013082P04AtanP6 q11EdgeS000G013082P04AtanP5_exact hBridge19
def q11EdgeS000G013082P04AtanSeries : QI := ⟨((3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177 : Rat) / (5005 * 2 ^ 494)), ((3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G013082P04AtanShifted : QI := ⟨((3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177 : Rat) / (5005 * 2 ^ 494)), ((3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G013082P04AtanPositive : QI := ⟨((7599688832802531474029643578763558258270524031555828115855494234328906049549426375654543464286160712943707184471701967911903026409224254715442593995745345269138587757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7599688832806972181836161322295397707979654613763585845294329273775477422639011947387597024046820474959935167692293424468302508062262226287686611056185117267412778899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G013082P04AtanValue : QI := ⟨((1711368819049 : Rat) / 1099511627776), ((1711368819051 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_753a4ce96ba7fde1 : q11EdgeS000G013082P04AtanSeries.lo = N3.frac (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_115a0b7b4ddb007d : q11EdgeS000G013082P04AtanSeries.hi = N3.frac (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanSeries_exact : atser q11EdgeS000G013082P04AtanRatio = q11EdgeS000G013082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082P04AtanRatio q11EdgeS000G013082P04AtanDown q11EdgeS000G013082P04AtanUp q11EdgeS000G013082P04AtanH0 q11EdgeS000G013082P04AtanP6 q11EdgeS000G013082P04AtanSeries
    q11EdgeS000G013082P04AtanDown_exact q11EdgeS000G013082P04AtanUp_exact q11EdgeS000G013082P04AtanH0_exact q11EdgeS000G013082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P04AtanDown = N3.frac (3935270607) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G013082P04AtanUp = N3.frac (15741082429) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P04AtanH0 = N3.frac (948046007074521457221058794408256154353221176737947608695274283712018018715803238525256873091495640993796604083630397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_55dd376c9d1c5bfd
  have hBridge7 : q11EdgeS000G013082P04AtanP6 = N3.frac (13794158798668047824923443241976484824431357235719367633010120768767313717309805594241185915889399545231297473396801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_eeae9255d4a14f62
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3935270607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3935270607 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3935270607 : Int) * (948046007074521457221058794408256154353221176737947608695274283712018018715803238525256873091495640993796604083630397 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (3730817585724078349192840575053666402353086392586797366004450508494883361706676370963853399801692017671512045386726871165840979 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanH0) = N3.frac (3730817585724078349192840575053666402353086392586797366004450508494883361706676370963853399801692017671512045386726871165840979) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3935270607 : Int) * (13794158798668047824923443241976484824431357235719367633010120768767313717309805594241185915889399545231297473396801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (54283747668688799355491508215382849314766275618843197946811891194850253294077185067901507403621928293227891963531795423128207 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanP6) = N3.frac (54283747668688799355491508215382849314766275618843197946811891194850253294077185067901507403621928293227891963531795423128207) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (54283747668688799355491508215382849314766275618843197946811891194850253294077185067901507403621928293227891963531795423128207 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (54283747668688799355491508215382849314766275618843197946811891194850253294077185067901507403621928293227891963531795423128207 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanP6) / (13 : Rat)) = N3.frac (54283747668688799355491508215382849314766275618843197946811891194850253294077185067901507403621928293227891963531795423128207) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3730817585724078349192840575053666402353086392586797366004450508494883361706676370963853399801692017671512045386726871165840979 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (54283747668688799355491508215382849314766275618843197946811891194850253294077185067901507403621928293227891963531795423128207 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanH0) - ((q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanP6) / (13 : Rat))) = N3.frac (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3730817585724078349192840575053666402353086392586797366004450508494883361706676370963853399801692017671512045386726871165840979 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (54283747668688799355491508215382849314766275618843197946811891194850253294077185067901507403621928293227891963531795423128207 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3664603887468999686258959283425787263890761506017587664331878670880220273377006861547330144401380436940471361690113525108201084167409136043543744823567 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanH0) + ((q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanP6) / (13 : Rat))) = N3.frac (3664603887468999686258959283425787263890761506017587664331878670880220273377006861547330144401380436940471361690113525108201084167409136043543744823567) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15741082429 : Int) * 274877906944 - (3935270607 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G013082P04AtanUp - q11EdgeS000G013082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3664603887468999686258959283425787263890761506017587664331878670880220273377006861547330144401380436940471361690113525108201084167409136043543744823567 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanH0) + ((q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P04AtanUp - q11EdgeS000G013082P04AtanDown)) = N3.frac (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082P04AtanSeries.lo = N3.frac (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_753a4ce96ba7fde1
  have hBridge52 : q11EdgeS000G013082P04AtanSeries.hi = N3.frac (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_115a0b7b4ddb007d
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanH0) - ((q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanP6) / (13 : Rat))) = q11EdgeS000G013082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanH0) + ((q11EdgeS000G013082P04AtanDown * q11EdgeS000G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P04AtanUp - q11EdgeS000G013082P04AtanDown)) = q11EdgeS000G013082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3e16c316db0e788d : q11EdgeS000G013082P04AtanShifted.lo = N3.frac (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_439db3c534d1459e : q11EdgeS000G013082P04AtanShifted.hi = N3.frac (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanShifted_exact : atanS q11EdgeS000G013082P04AtanReduced = q11EdgeS000G013082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082P04AtanReduced q11EdgeS000G013082P04AtanRatio q11EdgeS000G013082P04AtanIndex q11EdgeS000G013082P04AtanSeries q11EdgeS000G013082P04AtanShifted
    q11EdgeS000G013082P04AtanIndex_exact q11EdgeS000G013082P04AtanRatio_exact q11EdgeS000G013082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P04AtanSeries.lo = N3.frac (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_753a4ce96ba7fde1
  have hBridge5 : q11EdgeS000G013082P04AtanSeries.hi = N3.frac (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_115a0b7b4ddb007d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082P04AtanSeries.lo) = N3.frac (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082P04AtanSeries.hi) = N3.frac (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082P04AtanShifted.lo = N3.frac (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e16c316db0e788d
  have hBridge17 : q11EdgeS000G013082P04AtanShifted.hi = N3.frac (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_439db3c534d1459e
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082P04AtanSeries.lo) = q11EdgeS000G013082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082P04AtanSeries.hi) = q11EdgeS000G013082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c96a0cb83732a9c1 : q11EdgeS000G013082P04AtanPositive.lo = N3.frac (7599688832802531474029643578763558258270524031555828115855494234328906049549426375654543464286160712943707184471701967911903026409224254715442593995745345269138587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2162d0ea42619078 : q11EdgeS000G013082P04AtanPositive.hi = N3.frac (7599688832806972181836161322295397707979654613763585845294329273775477422639011947387597024046820474959935167692293424468302508062262226287686611056185117267412778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P04AtanPositive_exact : atanP q11EdgeS000G013082P04AtanMagnitude = q11EdgeS000G013082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082P04AtanMagnitude q11EdgeS000G013082P04AtanReduced q11EdgeS000G013082P04AtanShifted q11EdgeS000G013082P04AtanPositive
    q11EdgeS000G013082P04AtanReduced_exact q11EdgeS000G013082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P04AtanMagnitude = N3.frac (20703793499743138331) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (1 : Int) * 296404432500000000 < (20703793499743138331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20407389067243138330 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082P04AtanShifted.lo = N3.frac (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e16c316db0e788d
  have hBridge24 : q11EdgeS000G013082P04AtanShifted.hi = N3.frac (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_439db3c534d1459e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (3664603887701820666425328082606546666033447118461746064987240391949587213978549238315813767201225954305104107010536976029120266283078939637221591433487 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7599688832802531474029643578763558258270524031555828115855494234328906049549426375654543464286160712943707184471701967911903026409224254715442593995745345269138587757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P04AtanShifted.hi) = N3.frac (7599688832802531474029643578763558258270524031555828115855494234328906049549426375654543464286160712943707184471701967911903026409224254715442593995745345269138587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (3664603887468999686258917484940082373515257777556261819537906300847993764114587816391110109706343997507969077529412736223415298690597216561067936104177 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7599688832806972181836161322295397707979654613763585845294329273775477422639011947387597024046820474959935167692293424468302508062262226287686611056185117267412778899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P04AtanShifted.lo) = N3.frac (7599688832806972181836161322295397707979654613763585845294329273775477422639011947387597024046820474959935167692293424468302508062262226287686611056185117267412778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082P04AtanPositive.lo = N3.frac (7599688832802531474029643578763558258270524031555828115855494234328906049549426375654543464286160712943707184471701967911903026409224254715442593995745345269138587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c96a0cb83732a9c1
  have hBridge46 : q11EdgeS000G013082P04AtanPositive.hi = N3.frac (7599688832806972181836161322295397707979654613763585845294329273775477422639011947387597024046820474959935167692293424468302508062262226287686611056185117267412778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2162d0ea42619078
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7599688832802531474029643578763558258270524031555828115855494234328906049549426375654543464286160712943707184471701967911903026409224254715442593995745345269138587757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7599688832802531474029643578763558258270524031555828115855494234328906049549426375654543464286160712943707184471701967911903026409224254715442593995745345269138587757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P04AtanShifted.hi) = q11EdgeS000G013082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7599688832806972181836161322295397707979654613763585845294329273775477422639011947387597024046820474959935167692293424468302508062262226287686611056185117267412778899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7599688832806972181836161322295397707979654613763585845294329273775477422639011947387597024046820474959935167692293424468302508062262226287686611056185117267412778899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P04AtanShifted.lo) = q11EdgeS000G013082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082P04AtanValue_exact : atanI q11EdgeS000G013082P04AtanArgument = q11EdgeS000G013082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082P04AtanArgument q11EdgeS000G013082P04AtanMagnitude q11EdgeS000G013082P04AtanPositive q11EdgeS000G013082P04AtanValue
    q11EdgeS000G013082P04AtanMagnitude_exact q11EdgeS000G013082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P04AtanArgument = N3.frac (20703793499743138331) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (0 : Int) * 296404432500000000 ≤ (20703793499743138331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20703793499743138331 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P04AtanPositive.lo = N3.frac (7599688832802531474029643578763558258270524031555828115855494234328906049549426375654543464286160712943707184471701967911903026409224254715442593995745345269138587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c96a0cb83732a9c1
  have hBridge10 : q11EdgeS000G013082P04AtanPositive.hi = N3.frac (7599688832806972181836161322295397707979654613763585845294329273775477422639011947387597024046820474959935167692293424468302508062262226287686611056185117267412778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2162d0ea42619078
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1711368819049 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7599688832802531474029643578763558258270524031555828115855494234328906049549426375654543464286160712943707184471701967911903026409224254715442593995745345269138587757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1848403454148907564483193326712699116589676162698834146327632122395442658895660128262919724469802606868214807680270671789770885097599348885234553645709442032894738432 rfl
  have hInt13 : (7599688832802531474029643578763558258270524031555828115855494234328906049549426375654543464286160712943707184471701967911903026409224254715442593995745345269138587757 : Int) * 1099511627776 < ((1711368819049 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3034206387829699034912086090510675058495240619813097294313018059768615326352129536956496539852940304273952001776804374332640714363287484851634924754290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G013082P04AtanPositive.lo) = N3.frac (1711368819049) 1099511627776 := root129_rdn_cert (1711368819049 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1711368819051 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7599688832806972181836161322295397707979654613763585845294329273775477422639011947387597024046820474959935167692293424468302508062262226287686611056185117267412778899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1848403480992215618007202542667581114499044290526211956731842548125018923101203298477811362314665254120175278028777247721786664571945694349613359478469607343075098623 rfl
  have hInt17 : (7599688832806972181836161322295397707979654613763585845294329273775477422639011947387597024046820474959935167692293424468302508062262226287686611056185117267412778899 : Int) * 1099511627776 ≤ (1711368819051 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3034206360986390981388076874555793060585872491985719483908807634039039062146586366741604902008077657021991531428297798400624934888941139387256118921530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G013082P04AtanPositive.hi) = N3.frac (1711368819051) 1099511627776 := root129_rup_cert (1711368819051 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082P04AtanValue.lo = N3.frac (1711368819049) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G013082P04AtanValue.hi = N3.frac (1711368819051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711368819049 : Int) * 1099511627776 = (1711368819049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082P04AtanPositive.lo) = q11EdgeS000G013082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711368819051 : Int) * 1099511627776 = (1711368819051 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082P04AtanPositive.hi) = q11EdgeS000G013082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082P04 : EV := ⟨⟨((-215385570757 : Rat) / 274877906944), ((-430771140895 : Rat) / 549755813888)⟩, ⟨((1109590970543 : Rat) / 2199023255552), ((277397743009 : Rat) / 549755813888)⟩, ⟨((1711368819049 : Rat) / 1099511627776), ((1711368819051 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G013082P04AtU_exact : edge q11EdgeS000G013082P04U q11EdgeS000G013082Y = q11EdgeS000G013082P04 := by
  refine q11Edge082_exact q11EdgeS000G013082P04U q11EdgeS000G013082Y q11EdgeS000G013082P04LogArgument q11EdgeS000G013082P04AtanArgument q11EdgeS000G013082P04LogValue q11EdgeS000G013082P04AtanValue q11EdgeS000G013082P04
    q11EdgeS000G013082P04LogArgument_exact q11EdgeS000G013082P04AtanArgument_exact q11EdgeS000G013082P04LogValue_exact q11EdgeS000G013082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P04U = N3.frac (20703793499743138331) (12501340258005845000) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (12501340258005845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501340258005844999 rfl
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (20703793499743138331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20703793499743138331 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082P04LogValue.lo = N3.frac (1109590970543) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G013082P04LogValue.hi = N3.frac (277397743009) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109590970543 : Int) * (2199023255552 : Int) = (1109590970543 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.lo) = N3.frac (1109590970543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (277397743009 : Int) * (549755813888 : Int) = (277397743009 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.hi) = N3.frac (277397743009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082P04AtanValue.lo = N3.frac (1711368819049) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G013082P04AtanValue.hi = N3.frac (1711368819051) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109590970543 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089432285009 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089432285009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20703793499743138331 : Int) * (-1089432285009 : Int) * (27490737952923292903344701440000 : Int) = (-22555381060779648246510104579979 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.lo) - (1 : Rat))) = N3.frac (-22555381060779648246510104579979) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (1711368819049 : Int) * (85908556102885290322952192 : Int) = (3170358147552587716828125 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082P04AtanValue.lo) = N3.frac (3170358147552587716828125) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-22555381060779648246510104579979 : Int) * 85908556102885290322952192 + (3170358147552587716828125 : Int) * 27490737952923292903344701440000) * (27490737952923292903344701440000 : Int) = (-21540866453562820177125104579979 : Int) * 27490737952923292903344701440000 * 85908556102885290322952192 := rfl
  have hBridge57 : ((q11EdgeS000G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P04AtanValue.lo)) = N3.frac (-21540866453562820177125104579979) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((277397743009 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272358070879 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.hi) - (1 : Rat)) = N3.frac (-272358070879) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6872684488230823225836175360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20703793499743138331 : Int) * (-272358070879 : Int) * (6872684488230823225836175360000 : Int) = (-5638845257467221137848399762949 : Int) * 12501340258005845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.hi) - (1 : Rat))) = N3.frac (-5638845257467221137848399762949) (6872684488230823225836175360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (1711368819051 : Int) * (85908556102885290322952192 : Int) = (3170358147556292772234375 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082P04AtanValue.hi) = N3.frac (3170358147556292772234375) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6872684488230823225836175360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (185748229411643870968545280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5638845257467221137848399762949 : Int) * 85908556102885290322952192 + (3170358147556292772234375 : Int) * 6872684488230823225836175360000) * (185748229411643870968545280000 : Int) = (-145546394747641019353233777377 : Int) * 6872684488230823225836175360000 * 85908556102885290322952192 := rfl
  have hBridge77 : ((q11EdgeS000G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P04AtanValue.hi)) = N3.frac (-145546394747641019353233777377) (185748229411643870968545280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27490737952923292903344701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-861542283028 : Int) * 27490737952923292903344701440000 ≤ (-21540866453562820177125104579979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23732226883144239137696090423296 rfl
  have hInt80 : (-21540866453562820177125104579979 : Int) * 1099511627776 < ((-861542283028 : Int)+1) * 27490737952923292903344701440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3758511069779053765648611016703 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P04AtanValue.lo))) = N3.frac (-861542283028) 1099511627776 := root129_rdn_cert (-861542283028 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (185748229411643870968545280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-861542281790 : Int)-1) * 185748229411643870968545280000 < (-145546394747641019353233777377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38764093338492425852522856447 rfl
  have hInt84 : (-145546394747641019353233777377 : Int) * 1099511627776 ≤ (-861542281790 : Int) * 185748229411643870968545280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146984136073151445116022423552 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P04AtanValue.hi))) = N3.frac (-861542281790) 1099511627776 := root129_rup_cert (-861542281790 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082P04.g.lo = N3.frac (-215385570757) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-861542283028 : Int) * 274877906944 = (-215385570757 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P04AtanValue.lo))) = q11EdgeS000G013082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082P04.g.hi = N3.frac (-430771140895) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-861542281790 : Int) * 549755813888 = (-430771140895 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P04AtanValue.hi))) = q11EdgeS000G013082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082P04.l.lo = N3.frac (1109590970543) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109590970543 : Int) * 2199023255552 = (1109590970543 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.lo) = q11EdgeS000G013082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082P04.l.hi = N3.frac (277397743009) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (277397743009 : Int) * 549755813888 = (277397743009 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P04LogValue.hi) = q11EdgeS000G013082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082P04.a.lo = N3.frac (1711368819049) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711368819049 : Int) * 1099511627776 = (1711368819049 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G013082P04AtanValue.lo = q11EdgeS000G013082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082P04.a.hi = N3.frac (1711368819051) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711368819051 : Int) * 1099511627776 = (1711368819051 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G013082P04AtanValue.hi = q11EdgeS000G013082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082P04_exact : edge (q11EdgeS000G013082X - pinnedEdge 4) q11EdgeS000G013082Y = q11EdgeS000G013082P04 := by
  rw [q11EdgeS000G013082P04U_exact]
  exact q11EdgeS000G013082P04AtU_exact

end Li2Lean.P0.Q11Data
end
