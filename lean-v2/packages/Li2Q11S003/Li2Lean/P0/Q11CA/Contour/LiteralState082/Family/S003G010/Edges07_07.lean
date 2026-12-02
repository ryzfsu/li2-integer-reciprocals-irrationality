/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G010.Coordinates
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
def q11EdgeS003G010082P07U : Rat := ((49492438758234759323 : Rat) / 39503410242915025625)
def q11EdgeS003G010082P07LogArgument : Rat := ((2539820924115379372586890599857735418329 : Rat) / 1560519420820043763857472174394406640625)
def q11EdgeS003G010082P07AtanArgument : Rat := ((49492438758234759323 : Rat) / 9503653501562500000)
theorem q11EdgeS003G010082P07U_exact : q11EdgeS003G010082X - pinnedEdge 7 = q11EdgeS003G010082P07U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39503410242915025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 32 - (36 : Int) * 316027281943320205000) * (39503410242915025625 : Int) = (49492438758234759323 : Int) * 316027281943320205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G010082X - pinnedEdge 7) = N3.frac (49492438758234759323) (39503410242915025625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082P07U = N3.frac (49492438758234759323) (39503410242915025625) := rfl
  have hInt9 : (39503410242915025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39503410242915025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49492438758234759323 : Int) * 39503410242915025625 = (49492438758234759323 : Int) * 39503410242915025625 := rfl
  have hBridge12 : (q11EdgeS003G010082X - pinnedEdge 7) = q11EdgeS003G010082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082P07LogArgument_exact : q11EdgeS003G010082P07U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082P07LogArgument := by
  have hBridge1 : q11EdgeS003G010082P07U = N3.frac (49492438758234759323) (39503410242915025625) := rfl
  have hInt2 : (39503410242915025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39503410242915025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1560519420820043763857472174394406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49492438758234759323 : Int) * (49492438758234759323 : Int) * (1560519420820043763857472174394406640625 : Int) = (2449501494237618205396949193607735418329 : Int) * 39503410242915025625 * 39503410242915025625 := rfl
  have hBridge6 : (q11EdgeS003G010082P07U * q11EdgeS003G010082P07U) = N3.frac (2449501494237618205396949193607735418329) (1560519420820043763857472174394406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07U ^ 2) = (q11EdgeS003G010082P07U * q11EdgeS003G010082P07U) := pow_two q11EdgeS003G010082P07U
  have hBridge8 : (q11EdgeS003G010082P07U ^ 2) = N3.frac (2449501494237618205396949193607735418329) (1560519420820043763857472174394406640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt10 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15205845602500000 : Int) * (15205845602500000 : Int) * (3994929717299312035475128766449681 : Int) = (231217740487068588006250000000000 : Int) * 63205456388664041 * 63205456388664041 := rfl
  have hBridge14 : (q11EdgeS003G010082Y * q11EdgeS003G010082Y) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G010082Y ^ 2) = (q11EdgeS003G010082Y * q11EdgeS003G010082Y) := pow_two q11EdgeS003G010082Y
  have hBridge16 : (q11EdgeS003G010082Y ^ 2) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := hBridge15.trans hBridge14
  have hInt17 : (1560519420820043763857472174394406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1560519420820043763857472174394406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2449501494237618205396949193607735418329 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 1560519420820043763857472174394406640625) * (1560519420820043763857472174394406640625 : Int) = (2539820924115379372586890599857735418329 : Int) * 1560519420820043763857472174394406640625 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082P07U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (2539820924115379372586890599857735418329) (1560519420820043763857472174394406640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082P07LogArgument = N3.frac (2539820924115379372586890599857735418329) (1560519420820043763857472174394406640625) := rfl
  have hInt23 : (1560519420820043763857472174394406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1560519420820043763857472174394406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2539820924115379372586890599857735418329 : Int) * 1560519420820043763857472174394406640625 = (2539820924115379372586890599857735418329 : Int) * 1560519420820043763857472174394406640625 := rfl
  have hBridge26 : ((q11EdgeS003G010082P07U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082P07AtanArgument_exact : q11EdgeS003G010082P07U / q11EdgeS003G010082Y = q11EdgeS003G010082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G010082P07U = N3.frac (49492438758234759323) (39503410242915025625) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (39503410242915025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9503653501562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49492438758234759323 : Int) * 63205456388664041 * (9503653501562500000 : Int) = (49492438758234759323 : Int) * 39503410242915025625 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082P07U / q11EdgeS003G010082Y) = N3.frac (49492438758234759323) (9503653501562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082P07AtanArgument = N3.frac (49492438758234759323) (9503653501562500000) := rfl
  have hInt10 : (9503653501562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9503653501562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49492438758234759323 : Int) * 9503653501562500000 = (49492438758234759323 : Int) * 9503653501562500000 := rfl
  have hBridge13 : (q11EdgeS003G010082P07U / q11EdgeS003G010082Y) = q11EdgeS003G010082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082P07LogK : Int := 1
def q11EdgeS003G010082P07LogDown : Rat := ((447377104263 : Rat) / 549755813888)
def q11EdgeS003G010082P07LogUp : Rat := ((894754208527 : Rat) / 1099511627776)
def q11EdgeS003G010082P07LogY : Rat := ((-102378709625 : Rat) / 997132918151)
theorem q11EdgeS003G010082P07LogK_exact : logRed q11EdgeS003G010082P07LogArgument = q11EdgeS003G010082P07LogK := by
  have hBridge1 : q11EdgeS003G010082P07LogArgument = N3.frac (2539820924115379372586890599857735418329) (1560519420820043763857472174394406640625) := rfl
  have hInt2 : (1560519420820043763857472174394406640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-234119455336775533520685489371152829231 : Int) * 2539820924115379372586890599857735418329 + (381040750581859744689378850770072534872 : Int) * 1560519420820043763857472174394406640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082P07LogArgument.num = (2539820924115379372586890599857735418329 : Int) ∧ q11EdgeS003G010082P07LogArgument.den = (1560519420820043763857472174394406640625 : Nat) := N3.canonical hInt2 (-234119455336775533520685489371152829231) (381040750581859744689378850770072534872) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2539820924115379372586890599857735418329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2539820924115379372586890599857735418329 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2539820924115379372586890599857735418329 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1560519420820043763857472174394406640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1560519420820043763857472174394406640625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1560519420820043763857472174394406640625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1560519420820043763857472174394406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1560519420820043763857472174394406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2539820924115379372586890599857735418329 : Int) * 1 * (1560519420820043763857472174394406640625 : Int) = (2539820924115379372586890599857735418329 : Int) * 1560519420820043763857472174394406640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082P07LogArgument / pow2z (0 : Int)) = N3.frac (2539820924115379372586890599857735418329) (1560519420820043763857472174394406640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1560519420820043763857472174394406640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1560519420820043763857472174394406640624 rfl
  have hInt41 : (4 : Int) * 1560519420820043763857472174394406640625 < (2539820924115379372586890599857735418329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1377385089065963062330783101995579692486 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G010082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G010082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2539820924115379372586890599857735418329 : Int) - (Nat.log2 1560519420820043763857472174394406640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G010082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G010082P07LogDown_exact : rdn (q11EdgeS003G010082P07LogArgument / pow2z q11EdgeS003G010082P07LogK) = q11EdgeS003G010082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P07LogArgument = N3.frac (2539820924115379372586890599857735418329) (1560519420820043763857472174394406640625) := rfl
  have hInt10 : (1560519420820043763857472174394406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3121038841640087527714944348788813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2539820924115379372586890599857735418329 : Int) * 1 * (3121038841640087527714944348788813281250 : Int) = (2539820924115379372586890599857735418329 : Int) * 1560519420820043763857472174394406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P07LogArgument / pow2z q11EdgeS003G010082P07LogK) = N3.frac (2539820924115379372586890599857735418329) (3121038841640087527714944348788813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3121038841640087527714944348788813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (894754208526 : Int) * 3121038841640087527714944348788813281250 ≤ (2539820924115379372586890599857735418329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3064979174836555305340629644406309968804 rfl
  have hInt18 : (2539820924115379372586890599857735418329 : Int) * 1099511627776 < ((894754208526 : Int)+1) * 3121038841640087527714944348788813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56059666803532222374314704382503312445 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082P07LogArgument / pow2z q11EdgeS003G010082P07LogK)) = N3.frac (894754208526) 1099511627776 := root129_rdn_cert (894754208526 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P07LogDown = N3.frac (447377104263) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (894754208526 : Int) * 549755813888 = (447377104263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082P07LogArgument / pow2z q11EdgeS003G010082P07LogK)) = q11EdgeS003G010082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P07LogUp_exact : rup (q11EdgeS003G010082P07LogArgument / pow2z q11EdgeS003G010082P07LogK) = q11EdgeS003G010082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G010082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P07LogArgument = N3.frac (2539820924115379372586890599857735418329) (1560519420820043763857472174394406640625) := rfl
  have hInt10 : (1560519420820043763857472174394406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3121038841640087527714944348788813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2539820924115379372586890599857735418329 : Int) * 1 * (3121038841640087527714944348788813281250 : Int) = (2539820924115379372586890599857735418329 : Int) * 1560519420820043763857472174394406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P07LogArgument / pow2z q11EdgeS003G010082P07LogK) = N3.frac (2539820924115379372586890599857735418329) (3121038841640087527714944348788813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3121038841640087527714944348788813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((894754208527 : Int)-1) * 3121038841640087527714944348788813281250 < (2539820924115379372586890599857735418329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3064979174836555305340629644406309968803 rfl
  have hInt18 : (2539820924115379372586890599857735418329 : Int) * 1099511627776 ≤ (894754208527 : Int) * 3121038841640087527714944348788813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56059666803532222374314704382503312446 rfl
  have hBridge19 : (rup (q11EdgeS003G010082P07LogArgument / pow2z q11EdgeS003G010082P07LogK)) = N3.frac (894754208527) 1099511627776 := root129_rup_cert (894754208527 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P07LogUp = N3.frac (894754208527) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (894754208527 : Int) * 1099511627776 = (894754208527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082P07LogArgument / pow2z q11EdgeS003G010082P07LogK)) = q11EdgeS003G010082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P07LogY_exact : logCoordinate q11EdgeS003G010082P07LogDown = q11EdgeS003G010082P07LogY := by
  have hBridge1 : q11EdgeS003G010082P07LogDown = N3.frac (447377104263) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((447377104263 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-102378709625 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082P07LogDown - (1 : Rat)) = N3.frac (-102378709625) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((447377104263 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (997132918151 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082P07LogDown + (1 : Rat)) = N3.frac (997132918151) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102378709625 : Int) * 549755813888 * (997132918151 : Int) = (-102378709625 : Int) * 549755813888 * (997132918151 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082P07LogDown - (1 : Rat)) / (q11EdgeS003G010082P07LogDown + (1 : Rat))) = N3.frac (-102378709625) (997132918151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082P07LogDown = ((q11EdgeS003G010082P07LogDown - (1 : Rat)) / (q11EdgeS003G010082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082P07LogDown = N3.frac (-102378709625) (997132918151) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt23 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102378709625 : Int) * 997132918151 = (-102378709625 : Int) * 997132918151 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082P07LogDown = q11EdgeS003G010082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082P07LogH0 : Rat := ((675766821669880492794241047760769786941831947483779211016372900175751750138669484044449987495092707236477397208980878427068 : Rat) / 673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693)
def q11EdgeS003G010082P07LogH1 : Rat := ((227193247848007122267711866842136933889234422486376132343730614807702635979298641305983340436071431 : Rat) / 677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293)
def q11EdgeS003G010082P07LogH2 : Rat := ((686335260255570630108356601619492046737273839354381322428849258991009852768 : Rat) / 3405818981343244771682469121393309091028228358079233250864477732265334029465)
def q11EdgeS003G010082P07LogH3 : Rat := ((98678876789364902548287243633737246029342214489999 : Rat) / 685086563249603521860125892398047984810354614617493)
def q11EdgeS003G010082P07LogH4 : Rat := ((11031347222723938126612436 : Rat) / 98433131589572557660621299)
def q11EdgeS003G010082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P07LogP1 : Rat := ((10481400184480067640625 : Rat) / 994274056460328865258801)
def q11EdgeS003G010082P07LogP2 : Rat := ((109859749827218795969789106689575254150390625 : Rat) / 988580899350077232121393784124167366248707957601)
def q11EdgeS003G010082P07LogP3 : Rat := ((1151484002105945167185211680084179614961041857090237766265869140625 : Rat) / 982920340936001377108937697371806375477122181263847980047468321000096401)
def q11EdgeS003G010082P07LogP4 : Rat := ((12069164632099100270937422093409495095390917682880388143568008675638322889804840087890625 : Rat) / 977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201)
def q11EdgeS003G010082P07LogP5 : Rat := ((126501744401403817275284456990602173561580306825688181102059124439516031548795083206847914494574069976806640625 : Rat) / 971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001)
def q11EdgeS003G010082P07LogP6 : Rat := ((1325915407105924334217197619650852133632360436553249168374019537922835466145422326885044161200156961211141911917366087436676025390625 : Rat) / 966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801)
theorem q11EdgeS003G010082P07LogH6_exact : hsum (q11EdgeS003G010082P07LogY ^ 2) 6 0 = q11EdgeS003G010082P07LogH6 := by
  have hBridge1 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt2 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge6 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge8 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082P07LogH5_exact : hsum (q11EdgeS003G010082P07LogY ^ 2) 5 1 = q11EdgeS003G010082P07LogH5 := by
  have hBridge1 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt2 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge6 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge8 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10481400184480067640625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 994274056460328865258801 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH6)) = q11EdgeS003G010082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 5 0 q11EdgeS003G010082P07LogH6 q11EdgeS003G010082P07LogH5 q11EdgeS003G010082P07LogH6_exact hBridge32
theorem q11EdgeS003G010082P07LogH4_exact : hsum (q11EdgeS003G010082P07LogY ^ 2) 4 2 = q11EdgeS003G010082P07LogH4 := by
  have hBridge1 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt2 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge6 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge8 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P07LogH4 = N3.frac (11031347222723938126612436) (98433131589572557660621299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10937014621063617517846811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10481400184480067640625 : Int) * (1 : Int) * (10937014621063617517846811 : Int) = (10481400184480067640625 : Int) * 994274056460328865258801 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH5) = N3.frac (10481400184480067640625) (10937014621063617517846811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10937014621063617517846811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98433131589572557660621299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10937014621063617517846811 + (10481400184480067640625 : Int) * 9) * (98433131589572557660621299 : Int) = (11031347222723938126612436 : Int) * 9 * 10937014621063617517846811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH5)) = N3.frac (11031347222723938126612436) (98433131589572557660621299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98433131589572557660621299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98433131589572557660621299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11031347222723938126612436 : Int) * 98433131589572557660621299 = (11031347222723938126612436 : Int) * 98433131589572557660621299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH5)) = q11EdgeS003G010082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 4 1 q11EdgeS003G010082P07LogH5 q11EdgeS003G010082P07LogH4 q11EdgeS003G010082P07LogH5_exact hBridge32
theorem q11EdgeS003G010082P07LogH3_exact : hsum (q11EdgeS003G010082P07LogY ^ 2) 3 3 = q11EdgeS003G010082P07LogH3 := by
  have hBridge1 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt2 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge6 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge8 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P07LogH3 = N3.frac (98678876789364902548287243633737246029342214489999) (685086563249603521860125892398047984810354614617493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P07LogH4 = N3.frac (11031347222723938126612436) (98433131589572557660621299) := rfl
  have hInt19 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98433131589572557660621299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97869509035657645980017984628292569258622087802499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10481400184480067640625 : Int) * (11031347222723938126612436 : Int) * (97869509035657645980017984628292569258622087802499 : Int) = (115623964815322366895608429349239538674303812500 : Int) * 994274056460328865258801 * 98433131589572557660621299 := rfl
  have hBridge23 : ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH4) = N3.frac (115623964815322366895608429349239538674303812500) (97869509035657645980017984628292569258622087802499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97869509035657645980017984628292569258622087802499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (685086563249603521860125892398047984810354614617493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97869509035657645980017984628292569258622087802499 + (115623964815322366895608429349239538674303812500 : Int) * 7) * (685086563249603521860125892398047984810354614617493 : Int) = (98678876789364902548287243633737246029342214489999 : Int) * 7 * 97869509035657645980017984628292569258622087802499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH4)) = N3.frac (98678876789364902548287243633737246029342214489999) (685086563249603521860125892398047984810354614617493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (685086563249603521860125892398047984810354614617493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (685086563249603521860125892398047984810354614617493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98678876789364902548287243633737246029342214489999 : Int) * 685086563249603521860125892398047984810354614617493 = (98678876789364902548287243633737246029342214489999 : Int) * 685086563249603521860125892398047984810354614617493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH4)) = q11EdgeS003G010082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 3 2 q11EdgeS003G010082P07LogH4 q11EdgeS003G010082P07LogH3 q11EdgeS003G010082P07LogH4_exact hBridge32
theorem q11EdgeS003G010082P07LogH2_exact : hsum (q11EdgeS003G010082P07LogY ^ 2) 2 4 = q11EdgeS003G010082P07LogH2 := by
  have hBridge1 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt2 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge6 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge8 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P07LogH2 = N3.frac (686335260255570630108356601619492046737273839354381322428849258991009852768) (3405818981343244771682469121393309091028228358079233250864477732265334029465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P07LogH3 = N3.frac (98678876789364902548287243633737246029342214489999) (685086563249603521860125892398047984810354614617493) := rfl
  have hInt19 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (685086563249603521860125892398047984810354614617493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (681163796268648954336493824278661818205645671615846650172895546453066805893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10481400184480067640625 : Int) * (98678876789364902548287243633737246029342214489999 : Int) * (681163796268648954336493824278661818205645671615846650172895546453066805893 : Int) = (1034292797384335154372555468166045706325633547706934451190742507588609375 : Int) * 994274056460328865258801 * 685086563249603521860125892398047984810354614617493 := rfl
  have hBridge23 : ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH3) = N3.frac (1034292797384335154372555468166045706325633547706934451190742507588609375) (681163796268648954336493824278661818205645671615846650172895546453066805893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (681163796268648954336493824278661818205645671615846650172895546453066805893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3405818981343244771682469121393309091028228358079233250864477732265334029465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 681163796268648954336493824278661818205645671615846650172895546453066805893 + (1034292797384335154372555468166045706325633547706934451190742507588609375 : Int) * 5) * (3405818981343244771682469121393309091028228358079233250864477732265334029465 : Int) = (686335260255570630108356601619492046737273839354381322428849258991009852768 : Int) * 5 * 681163796268648954336493824278661818205645671615846650172895546453066805893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH3)) = N3.frac (686335260255570630108356601619492046737273839354381322428849258991009852768) (3405818981343244771682469121393309091028228358079233250864477732265334029465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3405818981343244771682469121393309091028228358079233250864477732265334029465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3405818981343244771682469121393309091028228358079233250864477732265334029465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (686335260255570630108356601619492046737273839354381322428849258991009852768 : Int) * 3405818981343244771682469121393309091028228358079233250864477732265334029465 = (686335260255570630108356601619492046737273839354381322428849258991009852768 : Int) * 3405818981343244771682469121393309091028228358079233250864477732265334029465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH3)) = q11EdgeS003G010082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 2 3 q11EdgeS003G010082P07LogH3 q11EdgeS003G010082P07LogH2 q11EdgeS003G010082P07LogH3_exact hBridge32
theorem q11EdgeS003G010082P07LogH1_exact : hsum (q11EdgeS003G010082P07LogY ^ 2) 1 5 = q11EdgeS003G010082P07LogH1 := by
  have hBridge1 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt2 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge6 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge8 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P07LogH1 = N3.frac (227193247848007122267711866842136933889234422486376132343730614807702635979298641305983340436071431) (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P07LogH2 = N3.frac (686335260255570630108356601619492046737273839354381322428849258991009852768) (3405818981343244771682469121393309091028228358079233250864477732265334029465) := rfl
  have hInt19 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3405818981343244771682469121393309091028228358079233250864477732265334029465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10481400184480067640625 : Int) * (686335260255570630108356601619492046737273839354381322428849258991009852768 : Int) * (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 : Int) = (1438750904691582647702272390212264395698842244071102823083059412962323876669184355483292477100000 : Int) * 994274056460328865258801 * 3405818981343244771682469121393309091028228358079233250864477732265334029465 := rfl
  have hBridge23 : ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH2) = N3.frac (1438750904691582647702272390212264395698842244071102823083059412962323876669184355483292477100000) (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 + (1438750904691582647702272390212264395698842244071102823083059412962323876669184355483292477100000 : Int) * 3) * (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 : Int) = (227193247848007122267711866842136933889234422486376132343730614807702635979298641305983340436071431 : Int) * 3 * 677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH2)) = N3.frac (227193247848007122267711866842136933889234422486376132343730614807702635979298641305983340436071431) (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227193247848007122267711866842136933889234422486376132343730614807702635979298641305983340436071431 : Int) * 677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 = (227193247848007122267711866842136933889234422486376132343730614807702635979298641305983340436071431 : Int) * 677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH2)) = q11EdgeS003G010082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 1 4 q11EdgeS003G010082P07LogH2 q11EdgeS003G010082P07LogH1 q11EdgeS003G010082P07LogH2_exact hBridge32
theorem q11EdgeS003G010082P07LogH0_exact : hsum (q11EdgeS003G010082P07LogY ^ 2) 0 6 = q11EdgeS003G010082P07LogH0 := by
  have hBridge1 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt2 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge6 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge8 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P07LogH0 = N3.frac (675766821669880492794241047760769786941831947483779211016372900175751750138669484044449987495092707236477397208980878427068) (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P07LogH1 = N3.frac (227193247848007122267711866842136933889234422486376132343730614807702635979298641305983340436071431) (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293) := rfl
  have hInt19 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10481400184480067640625 : Int) * (227193247848007122267711866842136933889234422486376132343730614807702635979298641305983340436071431 : Int) * (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 : Int) = (2381303349906727581830429296173413893352036358653212905331355453352455041132020291706658919821605328059244274524137484375 : Int) * 994274056460328865258801 * 677263490829946618860028783355774008480606740726915088561942666184220936307888370851500143876914293 := rfl
  have hBridge23 : ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH1) = N3.frac (2381303349906727581830429296173413893352036358653212905331355453352455041132020291706658919821605328059244274524137484375) (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 + (2381303349906727581830429296173413893352036358653212905331355453352455041132020291706658919821605328059244274524137484375 : Int) * 1) * (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 : Int) = (675766821669880492794241047760769786941831947483779211016372900175751750138669484044449987495092707236477397208980878427068 : Int) * 1 * 673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH1)) = N3.frac (675766821669880492794241047760769786941831947483779211016372900175751750138669484044449987495092707236477397208980878427068) (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (675766821669880492794241047760769786941831947483779211016372900175751750138669484044449987495092707236477397208980878427068 : Int) * 673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 = (675766821669880492794241047760769786941831947483779211016372900175751750138669484044449987495092707236477397208980878427068 : Int) * 673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P07LogY ^ 2) * q11EdgeS003G010082P07LogH1)) = q11EdgeS003G010082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 0 5 q11EdgeS003G010082P07LogH1 q11EdgeS003G010082P07LogH0 q11EdgeS003G010082P07LogH1_exact hBridge32
theorem q11EdgeS003G010082P07LogP0_exact : (q11EdgeS003G010082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P07LogP0 := by
  have hBridge1 : q11EdgeS003G010082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082P07LogP1_exact : (q11EdgeS003G010082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P07LogP1 := by
  have hBridge1 : q11EdgeS003G010082P07LogP1 = N3.frac (10481400184480067640625) (994274056460328865258801) := rfl
  have hBridge2 : q11EdgeS003G010082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt4 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge8 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge10 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10481400184480067640625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 1 * 994274056460328865258801 := rfl
  have hBridge15 : (q11EdgeS003G010082P07LogP0 * (q11EdgeS003G010082P07LogY ^ 2)) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10481400184480067640625 : Int) * 994274056460328865258801 = (10481400184480067640625 : Int) * 994274056460328865258801 := rfl
  have hBridge19 : (q11EdgeS003G010082P07LogP0 * (q11EdgeS003G010082P07LogY ^ 2)) = q11EdgeS003G010082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 0 q11EdgeS003G010082P07LogP0 q11EdgeS003G010082P07LogP1 q11EdgeS003G010082P07LogP0_exact hBridge19
theorem q11EdgeS003G010082P07LogP2_exact : (q11EdgeS003G010082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P07LogP2 := by
  have hBridge1 : q11EdgeS003G010082P07LogP2 = N3.frac (109859749827218795969789106689575254150390625) (988580899350077232121393784124167366248707957601) := rfl
  have hBridge2 : q11EdgeS003G010082P07LogP1 = N3.frac (10481400184480067640625) (994274056460328865258801) := rfl
  have hBridge3 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt4 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge8 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge10 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge9.trans hBridge8
  have hInt11 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (988580899350077232121393784124167366248707957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10481400184480067640625 : Int) * (10481400184480067640625 : Int) * (988580899350077232121393784124167366248707957601 : Int) = (109859749827218795969789106689575254150390625 : Int) * 994274056460328865258801 * 994274056460328865258801 := rfl
  have hBridge15 : (q11EdgeS003G010082P07LogP1 * (q11EdgeS003G010082P07LogY ^ 2)) = N3.frac (109859749827218795969789106689575254150390625) (988580899350077232121393784124167366248707957601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (988580899350077232121393784124167366248707957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (988580899350077232121393784124167366248707957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109859749827218795969789106689575254150390625 : Int) * 988580899350077232121393784124167366248707957601 = (109859749827218795969789106689575254150390625 : Int) * 988580899350077232121393784124167366248707957601 := rfl
  have hBridge19 : (q11EdgeS003G010082P07LogP1 * (q11EdgeS003G010082P07LogY ^ 2)) = q11EdgeS003G010082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 1 q11EdgeS003G010082P07LogP1 q11EdgeS003G010082P07LogP2 q11EdgeS003G010082P07LogP1_exact hBridge19
theorem q11EdgeS003G010082P07LogP3_exact : (q11EdgeS003G010082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P07LogP3 := by
  have hBridge1 : q11EdgeS003G010082P07LogP3 = N3.frac (1151484002105945167185211680084179614961041857090237766265869140625) (982920340936001377108937697371806375477122181263847980047468321000096401) := rfl
  have hBridge2 : q11EdgeS003G010082P07LogP2 = N3.frac (109859749827218795969789106689575254150390625) (988580899350077232121393784124167366248707957601) := rfl
  have hBridge3 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt4 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge8 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge10 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge9.trans hBridge8
  have hInt11 : (988580899350077232121393784124167366248707957601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (982920340936001377108937697371806375477122181263847980047468321000096401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109859749827218795969789106689575254150390625 : Int) * (10481400184480067640625 : Int) * (982920340936001377108937697371806375477122181263847980047468321000096401 : Int) = (1151484002105945167185211680084179614961041857090237766265869140625 : Int) * 988580899350077232121393784124167366248707957601 * 994274056460328865258801 := rfl
  have hBridge15 : (q11EdgeS003G010082P07LogP2 * (q11EdgeS003G010082P07LogY ^ 2)) = N3.frac (1151484002105945167185211680084179614961041857090237766265869140625) (982920340936001377108937697371806375477122181263847980047468321000096401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (982920340936001377108937697371806375477122181263847980047468321000096401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (982920340936001377108937697371806375477122181263847980047468321000096401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1151484002105945167185211680084179614961041857090237766265869140625 : Int) * 982920340936001377108937697371806375477122181263847980047468321000096401 = (1151484002105945167185211680084179614961041857090237766265869140625 : Int) * 982920340936001377108937697371806375477122181263847980047468321000096401 := rfl
  have hBridge19 : (q11EdgeS003G010082P07LogP2 * (q11EdgeS003G010082P07LogY ^ 2)) = q11EdgeS003G010082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 2 q11EdgeS003G010082P07LogP2 q11EdgeS003G010082P07LogP3 q11EdgeS003G010082P07LogP2_exact hBridge19
theorem q11EdgeS003G010082P07LogP4_exact : (q11EdgeS003G010082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P07LogP4 := by
  have hBridge1 : q11EdgeS003G010082P07LogP4 = N3.frac (12069164632099100270937422093409495095390917682880388143568008675638322889804840087890625) (977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201) := rfl
  have hBridge2 : q11EdgeS003G010082P07LogP3 = N3.frac (1151484002105945167185211680084179614961041857090237766265869140625) (982920340936001377108937697371806375477122181263847980047468321000096401) := rfl
  have hBridge3 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt4 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge8 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge10 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge9.trans hBridge8
  have hInt11 : (982920340936001377108937697371806375477122181263847980047468321000096401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1151484002105945167185211680084179614961041857090237766265869140625 : Int) * (10481400184480067640625 : Int) * (977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201 : Int) = (12069164632099100270937422093409495095390917682880388143568008675638322889804840087890625 : Int) * 982920340936001377108937697371806375477122181263847980047468321000096401 * 994274056460328865258801 := rfl
  have hBridge15 : (q11EdgeS003G010082P07LogP3 * (q11EdgeS003G010082P07LogY ^ 2)) = N3.frac (12069164632099100270937422093409495095390917682880388143568008675638322889804840087890625) (977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12069164632099100270937422093409495095390917682880388143568008675638322889804840087890625 : Int) * 977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201 = (12069164632099100270937422093409495095390917682880388143568008675638322889804840087890625 : Int) * 977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201 := rfl
  have hBridge19 : (q11EdgeS003G010082P07LogP3 * (q11EdgeS003G010082P07LogY ^ 2)) = q11EdgeS003G010082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 3 q11EdgeS003G010082P07LogP3 q11EdgeS003G010082P07LogP4 q11EdgeS003G010082P07LogP3_exact hBridge19
theorem q11EdgeS003G010082P07LogP5_exact : (q11EdgeS003G010082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P07LogP5 := by
  have hBridge1 : q11EdgeS003G010082P07LogP5 = N3.frac (126501744401403817275284456990602173561580306825688181102059124439516031548795083206847914494574069976806640625) (971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001) := rfl
  have hBridge2 : q11EdgeS003G010082P07LogP4 = N3.frac (12069164632099100270937422093409495095390917682880388143568008675638322889804840087890625) (977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201) := rfl
  have hBridge3 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt4 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge8 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge10 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge9.trans hBridge8
  have hInt11 : (977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12069164632099100270937422093409495095390917682880388143568008675638322889804840087890625 : Int) * (10481400184480067640625 : Int) * (971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001 : Int) = (126501744401403817275284456990602173561580306825688181102059124439516031548795083206847914494574069976806640625 : Int) * 977292194559807530822552356934738828976344503213441686236569503873334684426967346106060813675201 * 994274056460328865258801 := rfl
  have hBridge15 : (q11EdgeS003G010082P07LogP4 * (q11EdgeS003G010082P07LogY ^ 2)) = N3.frac (126501744401403817275284456990602173561580306825688181102059124439516031548795083206847914494574069976806640625) (971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126501744401403817275284456990602173561580306825688181102059124439516031548795083206847914494574069976806640625 : Int) * 971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001 = (126501744401403817275284456990602173561580306825688181102059124439516031548795083206847914494574069976806640625 : Int) * 971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001 := rfl
  have hBridge19 : (q11EdgeS003G010082P07LogP4 * (q11EdgeS003G010082P07LogY ^ 2)) = q11EdgeS003G010082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 4 q11EdgeS003G010082P07LogP4 q11EdgeS003G010082P07LogP5 q11EdgeS003G010082P07LogP4_exact hBridge19
theorem q11EdgeS003G010082P07LogP6_exact : (q11EdgeS003G010082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P07LogP6 := by
  have hBridge1 : q11EdgeS003G010082P07LogP6 = N3.frac (1325915407105924334217197619650852133632360436553249168374019537922835466145422326885044161200156961211141911917366087436676025390625) (966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801) := rfl
  have hBridge2 : q11EdgeS003G010082P07LogP5 = N3.frac (126501744401403817275284456990602173561580306825688181102059124439516031548795083206847914494574069976806640625) (971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001) := rfl
  have hBridge3 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hInt4 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge8 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge10 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge9.trans hBridge8
  have hInt11 : (971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126501744401403817275284456990602173561580306825688181102059124439516031548795083206847914494574069976806640625 : Int) * (10481400184480067640625 : Int) * (966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801 : Int) = (1325915407105924334217197619650852133632360436553249168374019537922835466145422326885044161200156961211141911917366087436676025390625 : Int) * 971696274631996775198283720728133294442250954004510819785052734087156269982016542211750834884951085004932399616820694001 * 994274056460328865258801 := rfl
  have hBridge15 : (q11EdgeS003G010082P07LogP5 * (q11EdgeS003G010082P07LogY ^ 2)) = N3.frac (1325915407105924334217197619650852133632360436553249168374019537922835466145422326885044161200156961211141911917366087436676025390625) (966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1325915407105924334217197619650852133632360436553249168374019537922835466145422326885044161200156961211141911917366087436676025390625 : Int) * 966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801 = (1325915407105924334217197619650852133632360436553249168374019537922835466145422326885044161200156961211141911917366087436676025390625 : Int) * 966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801 := rfl
  have hBridge19 : (q11EdgeS003G010082P07LogP5 * (q11EdgeS003G010082P07LogY ^ 2)) = q11EdgeS003G010082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07LogY ^ 2) 5 q11EdgeS003G010082P07LogP5 q11EdgeS003G010082P07LogP6 q11EdgeS003G010082P07LogP5_exact hBridge19
def q11EdgeS003G010082P07LogPositive : QI := ⟨((267772229663 : Rat) / 549755813888), ((8367882177 : Rat) / 17179869184)⟩
theorem q11EdgeS003G010082P07LogPositive_exact : logPos q11EdgeS003G010082P07LogArgument q11EdgeS003G010082P07LogK = q11EdgeS003G010082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082P07LogArgument q11EdgeS003G010082P07LogK q11EdgeS003G010082P07LogDown q11EdgeS003G010082P07LogUp q11EdgeS003G010082P07LogY q11EdgeS003G010082P07LogH0 q11EdgeS003G010082P07LogP6 q11EdgeS003G010082P07LogPositive
    q11EdgeS003G010082P07LogDown_exact q11EdgeS003G010082P07LogUp_exact q11EdgeS003G010082P07LogY_exact q11EdgeS003G010082P07LogH0_exact q11EdgeS003G010082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P07LogDown = N3.frac (447377104263) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G010082P07LogUp = N3.frac (894754208527) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G010082P07LogY = N3.frac (-102378709625) (997132918151) := rfl
  have hBridge7 : q11EdgeS003G010082P07LogH0 = N3.frac (675766821669880492794241047760769786941831947483779211016372900175751750138669484044449987495092707236477397208980878427068) (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693) := rfl
  have hBridge8 : q11EdgeS003G010082P07LogP6 = N3.frac (1325915407105924334217197619650852133632360436553249168374019537922835466145422326885044161200156961211141911917366087436676025390625) (966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (447377104263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447377104262 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (997132918151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997132918150 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102378709625 : Int) * 1 < (0 : Int) * 997132918151 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102378709624 rfl
  have hBridge16 : q11EdgeS003G010082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G010082P07LogY) = N3.frac (102378709625) (997132918151) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102378709625) (997132918151))
  have hInt18 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102378709625 : Int) * (675766821669880492794241047760769786941831947483779211016372900175751750138669484044449987495092707236477397208980878427068 : Int) * (671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643 : Int) = (-69184135209949852580233509100955606483790929716990081242256842267812399893532396590835315862594977386618455656734038794662221512129500 : Int) * 997132918151 * 673385518319973765212410618464596373048479911125125998111041544722399295097537463752743328575271101908418152934456740942693 := rfl
  have hBridge22 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogH0) = N3.frac (-69184135209949852580233509100955606483790929716990081242256842267812399893532396590835315862594977386618455656734038794662221512129500) (671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-69184135209949852580233509100955606483790929716990081242256842267812399893532396590835315862594977386618455656734038794662221512129500 : Int) * (671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643 : Int) = (-138368270419899705160467018201911212967581859433980162484513684535624799787064793181670631725189954773236911313468077589324443024259000 : Int) * 1 * 671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogH0)) = N3.frac (-138368270419899705160467018201911212967581859433980162484513684535624799787064793181670631725189954773236911313468077589324443024259000) (671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (963362415967648641668195750502603573479336489297676564377398402912357957888822768853021598067881648085148955076962785896279076355780562072879369026269390951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102378709625 : Int) * (1325915407105924334217197619650852133632360436553249168374019537922835466145422326885044161200156961211141911917366087436676025390625 : Int) * (963362415967648641668195750502603573479336489297676564377398402912357957888822768853021598067881648085148955076962785896279076355780562072879369026269390951 : Int) = (135745508451411089030043926783475784472959125637223332459236479667078647845153710427155766934812561036257886114855349660501815378665924072265625 : Int) * 997132918151 * 966132396625745184532869095028853856502588712015408229520582089793920595779529523956918088577622323275790183332728433916808152987225451293152801 := rfl
  have hBridge32 : ((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) = N3.frac (135745508451411089030043926783475784472959125637223332459236479667078647845153710427155766934812561036257886114855349660501815378665924072265625) (963362415967648641668195750502603573479336489297676564377398402912357957888822768853021598067881648085148955076962785896279076355780562072879369026269390951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (997132918151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102378709625 : Int) * (-102378709625 : Int) * (994274056460328865258801 : Int) = (10481400184480067640625 : Int) * 997132918151 * 997132918151 := rfl
  have hBridge37 : (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) = N3.frac (10481400184480067640625) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G010082P07LogY ^ 2) = (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogY) := pow_two q11EdgeS003G010082P07LogY
  have hBridge39 : (q11EdgeS003G010082P07LogY ^ 2) = N3.frac (10481400184480067640625) (994274056460328865258801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 994274056460328865258801 - (10481400184480067640625 : Int) * 1) * (994274056460328865258801 : Int) = (983792656275848797618176 : Int) * 1 * 994274056460328865258801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2)) = N3.frac (983792656275848797618176) (994274056460328865258801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (963362415967648641668195750502603573479336489297676564377398402912357957888822768853021598067881648085148955076962785896279076355780562072879369026269390951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (994274056460328865258801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (953206878931520255257805435877983433822338240823868765179489303008125346757766091163507803075695498079242611134214187138638116054414286943185407172805656576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (983792656275848797618176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (135745508451411089030043926783475784472959125637223332459236479667078647845153710427155766934812561036257886114855349660501815378665924072265625 : Int) * 994274056460328865258801 * (953206878931520255257805435877983433822338240823868765179489303008125346757766091163507803075695498079242611134214187138638116054414286943185407172805656576 : Int) = (135745508451411089030043926783475784472959125637223332459236479667078647845153710427155766934812561036257886114855349660501815378665924072265625 : Int) * 963362415967648641668195750502603573479336489297676564377398402912357957888822768853021598067881648085148955076962785896279076355780562072879369026269390951 * (983792656275848797618176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) / ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2))) = N3.frac (135745508451411089030043926783475784472959125637223332459236479667078647845153710427155766934812561036257886114855349660501815378665924072265625) (953206878931520255257805435877983433822338240823868765179489303008125346757766091163507803075695498079242611134214187138638116054414286943185407172805656576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (953206878931520255257805435877983433822338240823868765179489303008125346757766091163507803075695498079242611134214187138638116054414286943185407172805656576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (476603439465760127628902717938991716911169120411934382589744651504062673378883045581753901537847749039621305567107093569319058027207143471592703586402828288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (135745508451411089030043926783475784472959125637223332459236479667078647845153710427155766934812561036257886114855349660501815378665924072265625 : Int) * (476603439465760127628902717938991716911169120411934382589744651504062673378883045581753901537847749039621305567107093569319058027207143471592703586402828288 : Int) = (135745508451411089030043926783475784472959125637223332459236479667078647845153710427155766934812561036257886114855349660501815378665924072265625 : Int) * 1 * 953206878931520255257805435877983433822338240823868765179489303008125346757766091163507803075695498079242611134214187138638116054414286943185407172805656576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) / ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2)))) = N3.frac (135745508451411089030043926783475784472959125637223332459236479667078647845153710427155766934812561036257886114855349660501815378665924072265625) (476603439465760127628902717938991716911169120411934382589744651504062673378883045581753901537847749039621305567107093569319058027207143471592703586402828288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G010082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G010082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G010082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G010082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((894754208527 : Int) * 549755813888 - (447377104263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G010082P07LogUp - q11EdgeS003G010082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (894754208526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (447377104263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (894754208526 : Int) = (1 : Int) * 1099511627776 * (447377104263 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G010082P07LogUp - q11EdgeS003G010082P07LogDown) / q11EdgeS003G010082P07LogDown) = N3.frac (1) (894754208526) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (476603439465760127628902717938991716911169120411934382589744651504062673378883045581753901537847749039621305567107093569319058027207143471592703586402828288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-138368270419899705160467018201911212967581859433980162484513684535624799787064793181670631725189954773236911313468077589324443024259000 : Int) * 476603439465760127628902717938991716911169120411934382589744651504062673378883045581753901537847749039621305567107093569319058027207143471592703586402828288 - (135745508451411089030043926783475784472959125637223332459236479667078647845153710427155766934812561036257886114855349660501815378665924072265625 : Int) * 671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643) * (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 : Int) = (-22687614716812705081997062045152609405088677911526073993569813399519117016003269075053649989693456234225062827657049552781186758703023256802324138025248623375 : Int) * 671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643 * 476603439465760127628902717938991716911169120411934382589744651504062673378883045581753901537847749039621305567107093569319058027207143471592703586402828288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) / ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2))))) = N3.frac (-22687614716812705081997062045152609405088677911526073993569813399519117016003269075053649989693456234225062827657049552781186758703023256802324138025248623375) (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G010082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22687614716812705081997062045152609405088677911526073993569813399519117016003269075053649989693456234225062827657049552781186758703023256802324138025248623375 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528) * (52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000 : Int) = (25570248405931913843230998982242023505841121490324006122904462594405529250864196969172742392527445719905123960091488629964788003639942441105204244513547830373947192505448613 : Int) * 110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) / ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2))))) + ((q11EdgeS003G010082P07LogK : Rat) * L2.lo)) = N3.frac (25570248405931913843230998982242023505841121490324006122904462594405529250864196969172742392527445719905123960091488629964788003639942441105204244513547830373947192505448613) (52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (476603439465760127628902717938991716911169120411934382589744651504062673378883045581753901537847749039621305567107093569319058027207143471592703586402828288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-138368270419899705160467018201911212967581859433980162484513684535624799787064793181670631725189954773236911313468077589324443024259000 : Int) * 476603439465760127628902717938991716911169120411934382589744651504062673378883045581753901537847749039621305567107093569319058027207143471592703586402828288 + (135745508451411089030043926783475784472959125637223332459236479667078647845153710427155766934812561036257886114855349660501815378665924072265625 : Int) * 671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643) * (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 : Int) = (-22687614716749990657092510122020729110914712099099566877525416219922949762397078739749188975476110269901179424458298409396123587159871418097380481103861904625 : Int) * 671454866923019111456013928350861664538201381574898016194019369223040782334832919405820342753957099101882297987876253934060509750520643 * 476603439465760127628902717938991716911169120411934382589744651504062673378883045581753901537847749039621305567107093569319058027207143471592703586402828288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) / ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2))))) = N3.frac (-22687614716749990657092510122020729110914712099099566877525416219922949762397078739749188975476110269901179424458298409396123587159871418097380481103861904625) (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (894754208526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-22687614716749990657092510122020729110914712099099566877525416219922949762397078739749188975476110269901179424458298409396123587159871418097380481103861904625 : Int) * 894754208526 + (1 : Int) * 110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528) * (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 : Int) = (-22687614716626945251474402421400502603617114741761467768126964851215169854915329018584288200629296312602843155008501483875088702247155418956534602462458541297 : Int) * 110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 * 894754208526 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) / ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2))))) + ((q11EdgeS003G010082P07LogUp - q11EdgeS003G010082P07LogDown) / q11EdgeS003G010082P07LogDown)) = N3.frac (-22687614716626945251474402421400502603617114741761467768126964851215169854915329018584288200629296312602843155008501483875088702247155418956534602462458541297) (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G010082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22687614716626945251474402421400502603617114741761467768126964851215169854915329018584288200629296312602843155008501483875088702247155418956534602462458541297 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528) * (52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000 : Int) = (25570248406020491032978215692460785613191394478456727695803960873557018510329496132498433742803764224787748025444782477494318804479304383615953221205306430713807114212820827 : Int) * 110095394516590589482276527843907086606480066815156842378231014497438477550521983529385151255242830028152521586001738614512702404284850141937914528459053334528 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) / ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2))))) + ((q11EdgeS003G010082P07LogUp - q11EdgeS003G010082P07LogDown) / q11EdgeS003G010082P07LogDown)) + ((q11EdgeS003G010082P07LogK : Rat) * L2.hi)) = N3.frac (25570248406020491032978215692460785613191394478456727695803960873557018510329496132498433742803764224787748025444782477494318804479304383615953221205306430713807114212820827) (52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (535544459326 : Int) * 52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000 ≤ (25570248405931913843230998982242023505841121490324006122904462594405529250864196969172742392527445719905123960091488629964788003639942441105204244513547830373947192505448613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2638206340983640473661636511551363994516880709068215242618271132479623657740670497197349616178436073551151983238828276919682201273122795765521651536548413931032228751474688 rfl
  have hInt115 : (25570248405931913843230998982242023505841121490324006122904462594405529250864196969172742392527445719905123960091488629964788003639942441105204244513547830373947192505448613 : Int) * 1099511627776 < ((535544459326 : Int)+1) * 52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49859368711559327075794257884232578517270565701662548373100100496013913077089224297927253300178046445671356249832374294240015524158724844242410309741915586068967771248525311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) / ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2))))) + ((q11EdgeS003G010082P07LogK : Rat) * L2.lo))) = N3.frac (535544459326) 1099511627776 := root129_rdn_cert (535544459326 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((535544459328 : Int)-1) * 52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000 < (25570248406020491032978215692460785613191394478456727695803960873557018510329496132498433742803764224787748025444782477494318804479304383615953221205306430713807114212820827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47532281371226535942264559824174128862501661646055852590464699273257985377952553884951093387946543469199366570607992766175700979060214895039371753984893746227772383404490751 rfl
  have hInt119 : (25570248406020491032978215692460785613191394478456727695803960873557018510329496132498433742803764224787748025444782477494318804479304383615953221205306430713807114212820827 : Int) * 1099511627776 ≤ (535544459328 : Int) * 52497575052542967549455894395783942511787446410730763615718371628493536734829894795124602916356482519222508233071202571159697725431847640007931961278464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4965293681316431607191334571609813649285784764674911025253672355235551356877340910173509528409939050023141662463209804983996746371632744968560207293570253772227616595509248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) / ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2))))) + ((q11EdgeS003G010082P07LogUp - q11EdgeS003G010082P07LogDown) / q11EdgeS003G010082P07LogDown)) + ((q11EdgeS003G010082P07LogK : Rat) * L2.hi))) = N3.frac (535544459328) 1099511627776 := root129_rup_cert (535544459328 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G010082P07LogPositive.lo = N3.frac (267772229663) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G010082P07LogPositive.hi = N3.frac (8367882177) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (535544459326 : Int) * 549755813888 = (267772229663 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) / ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2))))) + ((q11EdgeS003G010082P07LogK : Rat) * L2.lo))) = q11EdgeS003G010082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (535544459328 : Int) * 17179869184 = (8367882177 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G010082P07LogY * q11EdgeS003G010082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P07LogY) * q11EdgeS003G010082P07LogP6) / ((1 : Rat) - (q11EdgeS003G010082P07LogY ^ 2))))) + ((q11EdgeS003G010082P07LogUp - q11EdgeS003G010082P07LogDown) / q11EdgeS003G010082P07LogDown)) + ((q11EdgeS003G010082P07LogK : Rat) * L2.hi))) = q11EdgeS003G010082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G010082P07LogValue : QI := ⟨((267772229663 : Rat) / 549755813888), ((8367882177 : Rat) / 17179869184)⟩
theorem q11EdgeS003G010082P07LogValue_exact : logI q11EdgeS003G010082P07LogArgument = q11EdgeS003G010082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082P07LogArgument q11EdgeS003G010082P07LogK q11EdgeS003G010082P07LogPositive q11EdgeS003G010082P07LogValue q11EdgeS003G010082P07LogK_exact q11EdgeS003G010082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P07LogArgument = N3.frac (2539820924115379372586890599857735418329) (1560519420820043763857472174394406640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1560519420820043763857472174394406640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1560519420820043763857472174394406640624 rfl
  have hInt7 : (0 : Int) * 1560519420820043763857472174394406640625 < (2539820924115379372586890599857735418329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2539820924115379372586890599857735418328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P07LogPositive.lo = N3.frac (267772229663) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G010082P07LogPositive.hi = N3.frac (8367882177) (17179869184) := rfl
  have hBridge11 : q11EdgeS003G010082P07LogValue.lo = N3.frac (267772229663) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G010082P07LogValue.hi = N3.frac (8367882177) (17179869184) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (267772229663 : Int) * 549755813888 = (267772229663 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G010082P07LogPositive.lo = q11EdgeS003G010082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8367882177 : Int) * 17179869184 = (8367882177 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS003G010082P07LogPositive.hi = q11EdgeS003G010082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082P07AtanMagnitude : Rat := ((49492438758234759323 : Rat) / 9503653501562500000)
def q11EdgeS003G010082P07AtanReduced : Rat := ((9503653501562500000 : Rat) / 49492438758234759323)
def q11EdgeS003G010082P07AtanRatio : Rat := ((-11477824751984759323 : Rat) / 207473408534501537292)
def q11EdgeS003G010082P07AtanDown : Rat := ((-7603385095 : Rat) / 137438953472)
def q11EdgeS003G010082P07AtanUp : Rat := ((-60827080759 : Rat) / 1099511627776)
def q11EdgeS003G010082P07AtanIndex : Nat := 1
theorem q11EdgeS003G010082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082P07AtanArgument = q11EdgeS003G010082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082P07AtanArgument = N3.frac (49492438758234759323) (9503653501562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9503653501562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9503653501562499999 rfl
  have hInt5 : (0 : Int) * 9503653501562500000 ≤ (49492438758234759323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49492438758234759323 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082P07AtanMagnitude = N3.frac (49492438758234759323) (9503653501562500000) := rfl
  have hInt8 : (9503653501562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9503653501562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49492438758234759323 : Int) * 9503653501562500000 = (49492438758234759323 : Int) * 9503653501562500000 := rfl
  have hBridge11 : q11EdgeS003G010082P07AtanArgument = q11EdgeS003G010082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082P07AtanMagnitude = q11EdgeS003G010082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G010082P07AtanMagnitude = N3.frac (49492438758234759323) (9503653501562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9503653501562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9503653501562499999 rfl
  have hInt5 : (1 : Int) * 9503653501562500000 < (49492438758234759323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39988785256672259322 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9503653501562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49492438758234759323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49492438758234759323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9503653501562500000 * (49492438758234759323 : Int) = (9503653501562500000 : Int) * 1 * (49492438758234759323 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082P07AtanMagnitude) = N3.frac (9503653501562500000) (49492438758234759323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082P07AtanReduced = N3.frac (9503653501562500000) (49492438758234759323) := rfl
  have hInt14 : (49492438758234759323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49492438758234759323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9503653501562500000 : Int) * 49492438758234759323 = (9503653501562500000 : Int) * 49492438758234759323 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082P07AtanMagnitude) = q11EdgeS003G010082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082P07AtanIndex_exact : atIdx q11EdgeS003G010082P07AtanReduced = q11EdgeS003G010082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G010082P07AtanReduced = N3.frac (9503653501562500000) (49492438758234759323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (49492438758234759323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49492438758234759322 rfl
  have hInt12 : (1 : Int) * 49492438758234759323 ≤ (9503653501562500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26536789254265240677 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G010082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (49492438758234759323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49492438758234759322 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (9503653501562500000 : Int) * 8 < (3 : Int) * 49492438758234759323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72448088262204277968 rfl
  have hBridge25 : q11EdgeS003G010082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G010082P07AtanIndex]
theorem q11EdgeS003G010082P07AtanRatio_exact : (q11EdgeS003G010082P07AtanReduced - (q11EdgeS003G010082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082P07AtanReduced * ((q11EdgeS003G010082P07AtanIndex : Rat) / 4)) = q11EdgeS003G010082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G010082P07AtanReduced = N3.frac (9503653501562500000) (49492438758234759323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G010082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G010082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G010082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49492438758234759323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (197969755032939037292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9503653501562500000 : Int) * 4 - (1 : Int) * 49492438758234759323) * (197969755032939037292 : Int) = (-11477824751984759323 : Int) * 49492438758234759323 * 4 := rfl
  have hBridge16 : (q11EdgeS003G010082P07AtanReduced - ((q11EdgeS003G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11477824751984759323) (197969755032939037292) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49492438758234759323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49492438758234759323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9503653501562500000 : Int) * (1 : Int) * (49492438758234759323 : Int) = (2375913375390625000 : Int) * 49492438758234759323 * 4 := rfl
  have hBridge22 : (q11EdgeS003G010082P07AtanReduced * ((q11EdgeS003G010082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2375913375390625000) (49492438758234759323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49492438758234759323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49492438758234759323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 49492438758234759323 + (2375913375390625000 : Int) * 1) * (49492438758234759323 : Int) = (51868352133625384323 : Int) * 1 * 49492438758234759323 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082P07AtanReduced * ((q11EdgeS003G010082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (51868352133625384323) (49492438758234759323) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (197969755032939037292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49492438758234759323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207473408534501537292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51868352133625384323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-11477824751984759323 : Int) * 49492438758234759323 * (207473408534501537292 : Int) = (-11477824751984759323 : Int) * 197969755032939037292 * (51868352133625384323 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082P07AtanReduced - ((q11EdgeS003G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P07AtanReduced * ((q11EdgeS003G010082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-11477824751984759323) (207473408534501537292) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082P07AtanRatio = N3.frac (-11477824751984759323) (207473408534501537292) := rfl
  have hInt35 : (207473408534501537292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (207473408534501537292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-11477824751984759323 : Int) * 207473408534501537292 = (-11477824751984759323 : Int) * 207473408534501537292 := rfl
  have hBridge38 : ((q11EdgeS003G010082P07AtanReduced - ((q11EdgeS003G010082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P07AtanReduced * ((q11EdgeS003G010082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082P07AtanDown_exact : rdn q11EdgeS003G010082P07AtanRatio = q11EdgeS003G010082P07AtanDown := by
  have hBridge1 : q11EdgeS003G010082P07AtanRatio = N3.frac (-11477824751984759323) (207473408534501537292) := rfl
  have hInt2 : 0 < (207473408534501537292 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-60827080760 : Int) * 207473408534501537292 ≤ (-11477824751984759323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98172045229313946272 rfl
  have hInt4 : (-11477824751984759323 : Int) * 1099511627776 < ((-60827080760 : Int)+1) * 207473408534501537292 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109301363305187591019 rfl
  have hBridge5 : (rdn q11EdgeS003G010082P07AtanRatio) = N3.frac (-60827080760) 1099511627776 := root129_rdn_cert (-60827080760 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-60827080760 : Int) * 137438953472 = (-7603385095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082P07AtanRatio) = q11EdgeS003G010082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082P07AtanUp_exact : rup q11EdgeS003G010082P07AtanRatio = q11EdgeS003G010082P07AtanUp := by
  have hBridge1 : q11EdgeS003G010082P07AtanRatio = N3.frac (-11477824751984759323) (207473408534501537292) := rfl
  have hInt2 : 0 < (207473408534501537292 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-60827080759 : Int)-1) * 207473408534501537292 < (-11477824751984759323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98172045229313946271 rfl
  have hInt4 : (-11477824751984759323 : Int) * 1099511627776 ≤ (-60827080759 : Int) * 207473408534501537292 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109301363305187591020 rfl
  have hBridge5 : (rup q11EdgeS003G010082P07AtanRatio) = N3.frac (-60827080759) 1099511627776 := root129_rup_cert (-60827080759 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P07AtanUp = N3.frac (-60827080759) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-60827080759 : Int) * 1099511627776 = (-60827080759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082P07AtanRatio) = q11EdgeS003G010082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082P07AtanH0 : Rat := ((1664903867175706976237972808578836990556043221825111776677619976460963760176093972544937985905870246881943784059057 : Rat) / (693 * 2 ^ 370))
def q11EdgeS003G010082P07AtanH1 : Rat := ((29355819405462735079924228041022258954125216424880949724337978484235978924243263102512796031 : Rat) / (693 * 2 ^ 296))
def q11EdgeS003G010082P07AtanH2 : Rat := ((4660624234046550538512104036712259976172258239666570422465907443931797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G010082P07AtanH3 : Rat := ((35240504818249049607654007508955927812186897119 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G010082P07AtanH4 : Rat := ((207263822062138575971399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G010082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P07AtanP1 : Rat := ((57811464902868159025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G010082P07AtanP2 : Rat := ((3342165474215556959611037781192688950625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G010082P07AtanP3 : Rat := ((193215482012190388272418982829104975907418806640252873140625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G010082P07AtanP4 : Rat := ((11170070057038498732231310686060297677269705459004136717413366157942963687890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G010082P07AtanP5 : Rat := ((645758113065059704651062151319470110584831889453803681864878518669150522245997108963233279306640625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G010082P07AtanP6 : Rat := ((37332222489203067491793767712782813369816981105450885337466920375524570283490686089792755995344556752325249551025390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G010082P07AtanH6_exact : hsum (-q11EdgeS003G010082P07AtanDown ^ 2) 6 0 = q11EdgeS003G010082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge8 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (-57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082P07AtanH5_exact : hsum (-q11EdgeS003G010082P07AtanDown ^ 2) 5 1 = q11EdgeS003G010082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge8 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (-57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-57811464902868159025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH6)) = q11EdgeS003G010082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P07AtanDown ^ 2) 5 0 q11EdgeS003G010082P07AtanH6 q11EdgeS003G010082P07AtanH5 q11EdgeS003G010082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_679c23778a907b8a : q11EdgeS003G010082P07AtanH4 = N3.frac (207263822062138575971399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanH4_exact : hsum (-q11EdgeS003G010082P07AtanDown ^ 2) 4 2 = q11EdgeS003G010082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge8 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (-57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P07AtanH4 = N3.frac (207263822062138575971399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_679c23778a907b8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-57811464902868159025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-57811464902868159025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH5) = N3.frac (-57811464902868159025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-57811464902868159025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207263822062138575971399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH5)) = N3.frac (207263822062138575971399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207263822062138575971399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207263822062138575971399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH5)) = q11EdgeS003G010082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P07AtanDown ^ 2) 4 1 q11EdgeS003G010082P07AtanH5 q11EdgeS003G010082P07AtanH4 q11EdgeS003G010082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cbc870714b1a9921 : q11EdgeS003G010082P07AtanH3 = N3.frac (35240504818249049607654007508955927812186897119) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanH3_exact : hsum (-q11EdgeS003G010082P07AtanDown ^ 2) 3 3 = q11EdgeS003G010082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge8 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (-57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P07AtanH3 = N3.frac (35240504818249049607654007508955927812186897119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cbc870714b1a9921
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P07AtanH4 = N3.frac (207263822062138575971399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_679c23778a907b8a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-57811464902868159025 : Int) * (207263822062138575971399 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-11982225174779635505510033559868116183725975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH4) = N3.frac (-11982225174779635505510033559868116183725975) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-11982225174779635505510033559868116183725975 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35240504818249049607654007508955927812186897119 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH4)) = N3.frac (35240504818249049607654007508955927812186897119) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35240504818249049607654007508955927812186897119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35240504818249049607654007508955927812186897119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH4)) = q11EdgeS003G010082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P07AtanDown ^ 2) 3 2 q11EdgeS003G010082P07AtanH4 q11EdgeS003G010082P07AtanH3 q11EdgeS003G010082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_afa856f64d5904a3 : q11EdgeS003G010082P07AtanH2 = N3.frac (4660624234046550538512104036712259976172258239666570422465907443931797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanH2_exact : hsum (-q11EdgeS003G010082P07AtanDown ^ 2) 2 4 = q11EdgeS003G010082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge8 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (-57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P07AtanH2 = N3.frac (4660624234046550538512104036712259976172258239666570422465907443931797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_afa856f64d5904a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P07AtanH3 = N3.frac (35240504818249049607654007508955927812186897119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cbc870714b1a9921
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-57811464902868159025 : Int) * (35240504818249049607654007508955927812186897119 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2037305207459561182791265422778207607075406307716751977058606348975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH3) = N3.frac (-2037305207459561182791265422778207607075406307716751977058606348975) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2037305207459561182791265422778207607075406307716751977058606348975 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4660624234046550538512104036712259976172258239666570422465907443931797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH3)) = N3.frac (4660624234046550538512104036712259976172258239666570422465907443931797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4660624234046550538512104036712259976172258239666570422465907443931797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4660624234046550538512104036712259976172258239666570422465907443931797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH3)) = q11EdgeS003G010082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P07AtanDown ^ 2) 2 3 q11EdgeS003G010082P07AtanH3 q11EdgeS003G010082P07AtanH2 q11EdgeS003G010082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fd60e3327c57a776 : q11EdgeS003G010082P07AtanH1 = N3.frac (29355819405462735079924228041022258954125216424880949724337978484235978924243263102512796031) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanH1_exact : hsum (-q11EdgeS003G010082P07AtanDown ^ 2) 1 5 = q11EdgeS003G010082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge8 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (-57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P07AtanH1 = N3.frac (29355819405462735079924228041022258954125216424880949724337978484235978924243263102512796031) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fd60e3327c57a776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P07AtanH2 = N3.frac (4660624234046550538512104036712259976172258239666570422465907443931797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_afa856f64d5904a3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-57811464902868159025 : Int) * (4660624234046550538512104036712259976172258239666570422465907443931797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-53887502866407790576456585388138246055358508671004894221299253317901091089910593010003585 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH2) = N3.frac (-53887502866407790576456585388138246055358508671004894221299253317901091089910593010003585) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-53887502866407790576456585388138246055358508671004894221299253317901091089910593010003585 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29355819405462735079924228041022258954125216424880949724337978484235978924243263102512796031 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH2)) = N3.frac (29355819405462735079924228041022258954125216424880949724337978484235978924243263102512796031) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29355819405462735079924228041022258954125216424880949724337978484235978924243263102512796031 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29355819405462735079924228041022258954125216424880949724337978484235978924243263102512796031 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH2)) = q11EdgeS003G010082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P07AtanDown ^ 2) 1 4 q11EdgeS003G010082P07AtanH2 q11EdgeS003G010082P07AtanH1 q11EdgeS003G010082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1fa4d3880d8300c3 : q11EdgeS003G010082P07AtanH0 = N3.frac (1664903867175706976237972808578836990556043221825111776677619976460963760176093972544937985905870246881943784059057) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanH0_exact : hsum (-q11EdgeS003G010082P07AtanDown ^ 2) 0 6 = q11EdgeS003G010082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge8 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (-57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P07AtanH0 = N3.frac (1664903867175706976237972808578836990556043221825111776677619976460963760176093972544937985905870246881943784059057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1fa4d3880d8300c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P07AtanH1 = N3.frac (29355819405462735079924228041022258954125216424880949724337978484235978924243263102512796031) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fd60e3327c57a776
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-57811464902868159025 : Int) * (29355819405462735079924228041022258954125216424880949724337978484235978924243263102512796031 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-1697102923253844935695086281973822854617136721797069812136330249380794734035846407093661715909937388014296829775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH1) = N3.frac (-1697102923253844935695086281973822854617136721797069812136330249380794734035846407093661715909937388014296829775) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-1697102923253844935695086281973822854617136721797069812136330249380794734035846407093661715909937388014296829775 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1664903867175706976237972808578836990556043221825111776677619976460963760176093972544937985905870246881943784059057 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH1)) = N3.frac (1664903867175706976237972808578836990556043221825111776677619976460963760176093972544937985905870246881943784059057) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1664903867175706976237972808578836990556043221825111776677619976460963760176093972544937985905870246881943784059057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1664903867175706976237972808578836990556043221825111776677619976460963760176093972544937985905870246881943784059057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P07AtanDown ^ 2)) * q11EdgeS003G010082P07AtanH1)) = q11EdgeS003G010082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P07AtanDown ^ 2) 0 5 q11EdgeS003G010082P07AtanH1 q11EdgeS003G010082P07AtanH0 q11EdgeS003G010082P07AtanH1_exact hBridge33
theorem q11EdgeS003G010082P07AtanP0_exact : (q11EdgeS003G010082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G010082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_150cc8fca0ff657b : q11EdgeS003G010082P07AtanP1 = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanP1_exact : (q11EdgeS003G010082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G010082P07AtanP1 = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_150cc8fca0ff657b
  have hBridge2 : q11EdgeS003G010082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge10 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (57811464902868159025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P07AtanP0 * (q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57811464902868159025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (57811464902868159025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P07AtanP0 * (q11EdgeS003G010082P07AtanDown ^ 2)) = q11EdgeS003G010082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07AtanDown ^ 2) 0 q11EdgeS003G010082P07AtanP0 q11EdgeS003G010082P07AtanP1 q11EdgeS003G010082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4ab5421806f7fc96 : q11EdgeS003G010082P07AtanP2 = N3.frac (3342165474215556959611037781192688950625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanP2_exact : (q11EdgeS003G010082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G010082P07AtanP2 = N3.frac (3342165474215556959611037781192688950625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ab5421806f7fc96
  have hBridge2 : q11EdgeS003G010082P07AtanP1 = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_150cc8fca0ff657b
  have hBridge3 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge10 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57811464902868159025 : Int) * (57811464902868159025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (3342165474215556959611037781192688950625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P07AtanP1 * (q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (3342165474215556959611037781192688950625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3342165474215556959611037781192688950625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (3342165474215556959611037781192688950625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P07AtanP1 * (q11EdgeS003G010082P07AtanDown ^ 2)) = q11EdgeS003G010082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07AtanDown ^ 2) 1 q11EdgeS003G010082P07AtanP1 q11EdgeS003G010082P07AtanP2 q11EdgeS003G010082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c5377ed9413015cf : q11EdgeS003G010082P07AtanP3 = N3.frac (193215482012190388272418982829104975907418806640252873140625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanP3_exact : (q11EdgeS003G010082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G010082P07AtanP3 = N3.frac (193215482012190388272418982829104975907418806640252873140625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c5377ed9413015cf
  have hBridge2 : q11EdgeS003G010082P07AtanP2 = N3.frac (3342165474215556959611037781192688950625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ab5421806f7fc96
  have hBridge3 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge10 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3342165474215556959611037781192688950625 : Int) * (57811464902868159025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (193215482012190388272418982829104975907418806640252873140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P07AtanP2 * (q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (193215482012190388272418982829104975907418806640252873140625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193215482012190388272418982829104975907418806640252873140625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (193215482012190388272418982829104975907418806640252873140625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P07AtanP2 * (q11EdgeS003G010082P07AtanDown ^ 2)) = q11EdgeS003G010082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07AtanDown ^ 2) 2 q11EdgeS003G010082P07AtanP2 q11EdgeS003G010082P07AtanP3 q11EdgeS003G010082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6f0b6a058f49144c : q11EdgeS003G010082P07AtanP4 = N3.frac (11170070057038498732231310686060297677269705459004136717413366157942963687890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanP4_exact : (q11EdgeS003G010082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G010082P07AtanP4 = N3.frac (11170070057038498732231310686060297677269705459004136717413366157942963687890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6f0b6a058f49144c
  have hBridge2 : q11EdgeS003G010082P07AtanP3 = N3.frac (193215482012190388272418982829104975907418806640252873140625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c5377ed9413015cf
  have hBridge3 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge10 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193215482012190388272418982829104975907418806640252873140625 : Int) * (57811464902868159025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (11170070057038498732231310686060297677269705459004136717413366157942963687890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P07AtanP3 * (q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (11170070057038498732231310686060297677269705459004136717413366157942963687890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11170070057038498732231310686060297677269705459004136717413366157942963687890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (11170070057038498732231310686060297677269705459004136717413366157942963687890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P07AtanP3 * (q11EdgeS003G010082P07AtanDown ^ 2)) = q11EdgeS003G010082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07AtanDown ^ 2) 3 q11EdgeS003G010082P07AtanP3 q11EdgeS003G010082P07AtanP4 q11EdgeS003G010082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d78c988c4b68507 : q11EdgeS003G010082P07AtanP5 = N3.frac (645758113065059704651062151319470110584831889453803681864878518669150522245997108963233279306640625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanP5_exact : (q11EdgeS003G010082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G010082P07AtanP5 = N3.frac (645758113065059704651062151319470110584831889453803681864878518669150522245997108963233279306640625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7d78c988c4b68507
  have hBridge2 : q11EdgeS003G010082P07AtanP4 = N3.frac (11170070057038498732231310686060297677269705459004136717413366157942963687890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6f0b6a058f49144c
  have hBridge3 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge10 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11170070057038498732231310686060297677269705459004136717413366157942963687890625 : Int) * (57811464902868159025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (645758113065059704651062151319470110584831889453803681864878518669150522245997108963233279306640625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P07AtanP4 * (q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (645758113065059704651062151319470110584831889453803681864878518669150522245997108963233279306640625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (645758113065059704651062151319470110584831889453803681864878518669150522245997108963233279306640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (645758113065059704651062151319470110584831889453803681864878518669150522245997108963233279306640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P07AtanP4 * (q11EdgeS003G010082P07AtanDown ^ 2)) = q11EdgeS003G010082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07AtanDown ^ 2) 4 q11EdgeS003G010082P07AtanP4 q11EdgeS003G010082P07AtanP5 q11EdgeS003G010082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d75a1a0a36033050 : q11EdgeS003G010082P07AtanP6 = N3.frac (37332222489203067491793767712782813369816981105450885337466920375524570283490686089792755995344556752325249551025390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanP6_exact : (q11EdgeS003G010082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G010082P07AtanP6 = N3.frac (37332222489203067491793767712782813369816981105450885337466920375524570283490686089792755995344556752325249551025390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d75a1a0a36033050
  have hBridge2 : q11EdgeS003G010082P07AtanP5 = N3.frac (645758113065059704651062151319470110584831889453803681864878518669150522245997108963233279306640625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7d78c988c4b68507
  have hBridge3 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7603385095 : Int) * (-7603385095 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (57811464902868159025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P07AtanDown ^ 2) = (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanDown) := pow_two q11EdgeS003G010082P07AtanDown
  have hBridge10 : (q11EdgeS003G010082P07AtanDown ^ 2) = N3.frac (57811464902868159025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (645758113065059704651062151319470110584831889453803681864878518669150522245997108963233279306640625 : Int) * (57811464902868159025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (37332222489203067491793767712782813369816981105450885337466920375524570283490686089792755995344556752325249551025390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P07AtanP5 * (q11EdgeS003G010082P07AtanDown ^ 2)) = N3.frac (37332222489203067491793767712782813369816981105450885337466920375524570283490686089792755995344556752325249551025390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37332222489203067491793767712782813369816981105450885337466920375524570283490686089792755995344556752325249551025390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (37332222489203067491793767712782813369816981105450885337466920375524570283490686089792755995344556752325249551025390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P07AtanP5 * (q11EdgeS003G010082P07AtanDown ^ 2)) = q11EdgeS003G010082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P07AtanDown ^ 2) 5 q11EdgeS003G010082P07AtanP5 q11EdgeS003G010082P07AtanP6 q11EdgeS003G010082P07AtanP5_exact hBridge19
def q11EdgeS003G010082P07AtanSeries : QI := ⟨((-3108559472426462195175547492755016722219982619120788366572969808492053891673052969968993408768903812549435237885017781167505713664298099446504041555 : Rat) / (9009 * 2 ^ 481)), ((-3108559472375304848107858642248038754245712392586819588540313807423905696145796351125540431308159171062525838151899786036451769044961192194475217837 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS003G010082P07AtanShifted : QI := ⟨((5088290403496534908273363958089068551767404836435756003718637216946572781065765943460916314369551969426720587244750601316165258393171404517759069446998856381475473 : Rat) / (4295825958251953125 * 2 ^ 481)), ((5088290403520928632323973633146558454275347734378678271168308239236432121695161046457987043358606513576865522119816400935730014743320519276579215516324700502119791 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G010082P07AtanPositive : QI := ⟨((37042001615872047966819336212721573027944253748436239124071923044501338513256835957293990761318342051828383771566127255683888572866795009614283430666425011201616529 : Rat) / (4295825958251953125 * 2 ^ 481)), ((37042001615896441691004050772354891358780314062013348304289429305568686205222186418077549899326043162711239724443221516608017236947393573271729383605709294969574767 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G010082P07AtanValue : QI := ⟨((1518517077941 : Rat) / 1099511627776), ((1518517077943 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_64cc13bfcd3e9ed5 : q11EdgeS003G010082P07AtanSeries.lo = N3.frac (-3108559472426462195175547492755016722219982619120788366572969808492053891673052969968993408768903812549435237885017781167505713664298099446504041555) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca4a4606a3a67ce1 : q11EdgeS003G010082P07AtanSeries.hi = N3.frac (-3108559472375304848107858642248038754245712392586819588540313807423905696145796351125540431308159171062525838151899786036451769044961192194475217837) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanSeries_exact : atser q11EdgeS003G010082P07AtanRatio = q11EdgeS003G010082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082P07AtanRatio q11EdgeS003G010082P07AtanDown q11EdgeS003G010082P07AtanUp q11EdgeS003G010082P07AtanH0 q11EdgeS003G010082P07AtanP6 q11EdgeS003G010082P07AtanSeries
    q11EdgeS003G010082P07AtanDown_exact q11EdgeS003G010082P07AtanUp_exact q11EdgeS003G010082P07AtanH0_exact q11EdgeS003G010082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P07AtanDown = N3.frac (-7603385095) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G010082P07AtanUp = N3.frac (-60827080759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G010082P07AtanH0 = N3.frac (1664903867175706976237972808578836990556043221825111776677619976460963760176093972544937985905870246881943784059057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1fa4d3880d8300c3
  have hBridge7 : q11EdgeS003G010082P07AtanP6 = N3.frac (37332222489203067491793767712782813369816981105450885337466920375524570283490686089792755995344556752325249551025390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d75a1a0a36033050
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7603385095 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7603385094 rfl
  have hBridge11 : q11EdgeS003G010082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-7603385095 : Int) * (1664903867175706976237972808578836990556043221825111776677619976460963760176093972544937985905870246881943784059057 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (-12658905248291630169215321625763617306428474795000833579499584349097542703458067486167520699736013908146141592342532593555415 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanH0) = N3.frac (-12658905248291630169215321625763617306428474795000833579499584349097542703458067486167520699736013908146141592342532593555415) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G010082P07AtanDown) = N3.frac (7603385095) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7603385095) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7603385095 : Int) * (37332222489203067491793767712782813369816981105450885337466920375524570283490686089792755995344556752325249551025390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (283851264037630401795383768241265084148233157015081884829450027438815320499773007186454072573974692200011409028421897044677734375 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G010082P07AtanDown) * q11EdgeS003G010082P07AtanP6) = N3.frac (283851264037630401795383768241265084148233157015081884829450027438815320499773007186454072573974692200011409028421897044677734375) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (283851264037630401795383768241265084148233157015081884829450027438815320499773007186454072573974692200011409028421897044677734375 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (283851264037630401795383768241265084148233157015081884829450027438815320499773007186454072573974692200011409028421897044677734375 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G010082P07AtanDown) * q11EdgeS003G010082P07AtanP6) / (13 : Rat)) = N3.frac (283851264037630401795383768241265084148233157015081884829450027438815320499773007186454072573974692200011409028421897044677734375) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-12658905248291630169215321625763617306428474795000833579499584349097542703458067486167520699736013908146141592342532593555415 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (283851264037630401795383768241265084148233157015081884829450027438815320499773007186454072573974692200011409028421897044677734375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-3108559472426462195175547492755016722219982619120788366572969808492053891673052969968993408768903812549435237885017781167505713664298099446504041555 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanH0) - (((-q11EdgeS003G010082P07AtanDown) * q11EdgeS003G010082P07AtanP6) / (13 : Rat))) = N3.frac (-3108559472426462195175547492755016722219982619120788366572969808492053891673052969968993408768903812549435237885017781167505713664298099446504041555) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-12658905248291630169215321625763617306428474795000833579499584349097542703458067486167520699736013908146141592342532593555415 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (283851264037630401795383768241265084148233157015081884829450027438815320499773007186454072573974692200011409028421897044677734375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-3108559472426461801757695536599279833818079836727381737121814185588561518055314939770959196083515852124090650356094391951692800271548795523164197805 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanH0) + (((-q11EdgeS003G010082P07AtanDown) * q11EdgeS003G010082P07AtanP6) / (13 : Rat))) = N3.frac (-3108559472426461801757695536599279833818079836727381737121814185588561518055314939770959196083515852124090650356094391951692800271548795523164197805) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-60827080759 : Int) * 137438953472 - (-7603385095 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G010082P07AtanUp - q11EdgeS003G010082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3108559472426461801757695536599279833818079836727381737121814185588561518055314939770959196083515852124090650356094391951692800271548795523164197805 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-3108559472375304848107858642248038754245712392586819588540313807423905696145796351125540431308159171062525838151899786036451769044961192194475217837 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanH0) + (((-q11EdgeS003G010082P07AtanDown) * q11EdgeS003G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P07AtanUp - q11EdgeS003G010082P07AtanDown)) = N3.frac (-3108559472375304848107858642248038754245712392586819588540313807423905696145796351125540431308159171062525838151899786036451769044961192194475217837) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G010082P07AtanSeries.lo = N3.frac (-3108559472426462195175547492755016722219982619120788366572969808492053891673052969968993408768903812549435237885017781167505713664298099446504041555) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_64cc13bfcd3e9ed5
  have hBridge53 : q11EdgeS003G010082P07AtanSeries.hi = N3.frac (-3108559472375304848107858642248038754245712392586819588540313807423905696145796351125540431308159171062525838151899786036451769044961192194475217837) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ca4a4606a3a67ce1
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3108559472426462195175547492755016722219982619120788366572969808492053891673052969968993408768903812549435237885017781167505713664298099446504041555 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-3108559472426462195175547492755016722219982619120788366572969808492053891673052969968993408768903812549435237885017781167505713664298099446504041555 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanH0) - (((-q11EdgeS003G010082P07AtanDown) * q11EdgeS003G010082P07AtanP6) / (13 : Rat))) = q11EdgeS003G010082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3108559472375304848107858642248038754245712392586819588540313807423905696145796351125540431308159171062525838151899786036451769044961192194475217837 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-3108559472375304848107858642248038754245712392586819588540313807423905696145796351125540431308159171062525838151899786036451769044961192194475217837 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G010082P07AtanDown * q11EdgeS003G010082P07AtanH0) + (((-q11EdgeS003G010082P07AtanDown) * q11EdgeS003G010082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P07AtanUp - q11EdgeS003G010082P07AtanDown)) = q11EdgeS003G010082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0b2c38f9661c5d33 : q11EdgeS003G010082P07AtanShifted.lo = N3.frac (5088290403496534908273363958089068551767404836435756003718637216946572781065765943460916314369551969426720587244750601316165258393171404517759069446998856381475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_835d813ed8d49b25 : q11EdgeS003G010082P07AtanShifted.hi = N3.frac (5088290403520928632323973633146558454275347734378678271168308239236432121695161046457987043358606513576865522119816400935730014743320519276579215516324700502119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanShifted_exact : atanS q11EdgeS003G010082P07AtanReduced = q11EdgeS003G010082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082P07AtanReduced q11EdgeS003G010082P07AtanRatio q11EdgeS003G010082P07AtanIndex q11EdgeS003G010082P07AtanSeries q11EdgeS003G010082P07AtanShifted
    q11EdgeS003G010082P07AtanIndex_exact q11EdgeS003G010082P07AtanRatio_exact q11EdgeS003G010082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G010082P07AtanSeries.lo = N3.frac (-3108559472426462195175547492755016722219982619120788366572969808492053891673052969968993408768903812549435237885017781167505713664298099446504041555) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_64cc13bfcd3e9ed5
  have hBridge9 : q11EdgeS003G010082P07AtanSeries.hi = N3.frac (-3108559472375304848107858642248038754245712392586819588540313807423905696145796351125540431308159171062525838151899786036451769044961192194475217837) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ca4a4606a3a67ce1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-3108559472426462195175547492755016722219982619120788366572969808492053891673052969968993408768903812549435237885017781167505713664298099446504041555 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (5088290403496534908273363958089068551767404836435756003718637216946572781065765943460916314369551969426720587244750601316165258393171404517759069446998856381475473 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G010082P07AtanSeries.lo) = N3.frac (5088290403496534908273363958089068551767404836435756003718637216946572781065765943460916314369551969426720587244750601316165258393171404517759069446998856381475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-3108559472375304848107858642248038754245712392586819588540313807423905696145796351125540431308159171062525838151899786036451769044961192194475217837 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (5088290403520928632323973633146558454275347734378678271168308239236432121695161046457987043358606513576865522119816400935730014743320519276579215516324700502119791 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G010082P07AtanSeries.hi) = N3.frac (5088290403520928632323973633146558454275347734378678271168308239236432121695161046457987043358606513576865522119816400935730014743320519276579215516324700502119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G010082P07AtanShifted.lo = N3.frac (5088290403496534908273363958089068551767404836435756003718637216946572781065765943460916314369551969426720587244750601316165258393171404517759069446998856381475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0b2c38f9661c5d33
  have hBridge21 : q11EdgeS003G010082P07AtanShifted.hi = N3.frac (5088290403520928632323973633146558454275347734378678271168308239236432121695161046457987043358606513576865522119816400935730014743320519276579215516324700502119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_835d813ed8d49b25
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5088290403496534908273363958089068551767404836435756003718637216946572781065765943460916314369551969426720587244750601316165258393171404517759069446998856381475473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (5088290403496534908273363958089068551767404836435756003718637216946572781065765943460916314369551969426720587244750601316165258393171404517759069446998856381475473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G010082P07AtanSeries.lo) = q11EdgeS003G010082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5088290403520928632323973633146558454275347734378678271168308239236432121695161046457987043358606513576865522119816400935730014743320519276579215516324700502119791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (5088290403520928632323973633146558454275347734378678271168308239236432121695161046457987043358606513576865522119816400935730014743320519276579215516324700502119791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G010082P07AtanSeries.hi) = q11EdgeS003G010082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G010082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5fe31951dd061454 : q11EdgeS003G010082P07AtanPositive.lo = N3.frac (37042001615872047966819336212721573027944253748436239124071923044501338513256835957293990761318342051828383771566127255683888572866795009614283430666425011201616529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48bbe00d2108040b : q11EdgeS003G010082P07AtanPositive.hi = N3.frac (37042001615896441691004050772354891358780314062013348304289429305568686205222186418077549899326043162711239724443221516608017236947393573271729383605709294969574767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P07AtanPositive_exact : atanP q11EdgeS003G010082P07AtanMagnitude = q11EdgeS003G010082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082P07AtanMagnitude q11EdgeS003G010082P07AtanReduced q11EdgeS003G010082P07AtanShifted q11EdgeS003G010082P07AtanPositive
    q11EdgeS003G010082P07AtanReduced_exact q11EdgeS003G010082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P07AtanMagnitude = N3.frac (49492438758234759323) (9503653501562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9503653501562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9503653501562499999 rfl
  have hInt7 : (1 : Int) * 9503653501562500000 < (49492438758234759323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39988785256672259322 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082P07AtanShifted.lo = N3.frac (5088290403496534908273363958089068551767404836435756003718637216946572781065765943460916314369551969426720587244750601316165258393171404517759069446998856381475473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0b2c38f9661c5d33
  have hBridge24 : q11EdgeS003G010082P07AtanShifted.hi = N3.frac (5088290403520928632323973633146558454275347734378678271168308239236432121695161046457987043358606513576865522119816400935730014743320519276579215516324700502119791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_835d813ed8d49b25
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (5088290403520928632323973633146558454275347734378678271168308239236432121695161046457987043358606513576865522119816400935730014743320519276579215516324700502119791 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37042001615872047966819336212721573027944253748436239124071923044501338513256835957293990761318342051828383771566127255683888572866795009614283430666425011201616529 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P07AtanShifted.hi) = N3.frac (37042001615872047966819336212721573027944253748436239124071923044501338513256835957293990761318342051828383771566127255683888572866795009614283430666425011201616529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (5088290403496534908273363958089068551767404836435756003718637216946572781065765943460916314369551969426720587244750601316165258393171404517759069446998856381475473 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37042001615896441691004050772354891358780314062013348304289429305568686205222186418077549899326043162711239724443221516608017236947393573271729383605709294969574767 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P07AtanShifted.lo) = N3.frac (37042001615896441691004050772354891358780314062013348304289429305568686205222186418077549899326043162711239724443221516608017236947393573271729383605709294969574767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082P07AtanPositive.lo = N3.frac (37042001615872047966819336212721573027944253748436239124071923044501338513256835957293990761318342051828383771566127255683888572866795009614283430666425011201616529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5fe31951dd061454
  have hBridge46 : q11EdgeS003G010082P07AtanPositive.hi = N3.frac (37042001615896441691004050772354891358780314062013348304289429305568686205222186418077549899326043162711239724443221516608017236947393573271729383605709294969574767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_48bbe00d2108040b
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (37042001615872047966819336212721573027944253748436239124071923044501338513256835957293990761318342051828383771566127255683888572866795009614283430666425011201616529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37042001615872047966819336212721573027944253748436239124071923044501338513256835957293990761318342051828383771566127255683888572866795009614283430666425011201616529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P07AtanShifted.hi) = q11EdgeS003G010082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (37042001615896441691004050772354891358780314062013348304289429305568686205222186418077549899326043162711239724443221516608017236947393573271729383605709294969574767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37042001615896441691004050772354891358780314062013348304289429305568686205222186418077549899326043162711239724443221516608017236947393573271729383605709294969574767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P07AtanShifted.lo) = q11EdgeS003G010082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082P07AtanValue_exact : atanI q11EdgeS003G010082P07AtanArgument = q11EdgeS003G010082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082P07AtanArgument q11EdgeS003G010082P07AtanMagnitude q11EdgeS003G010082P07AtanPositive q11EdgeS003G010082P07AtanValue
    q11EdgeS003G010082P07AtanMagnitude_exact q11EdgeS003G010082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P07AtanArgument = N3.frac (49492438758234759323) (9503653501562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9503653501562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9503653501562499999 rfl
  have hInt7 : (0 : Int) * 9503653501562500000 ≤ (49492438758234759323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49492438758234759323 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P07AtanPositive.lo = N3.frac (37042001615872047966819336212721573027944253748436239124071923044501338513256835957293990761318342051828383771566127255683888572866795009614283430666425011201616529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5fe31951dd061454
  have hBridge10 : q11EdgeS003G010082P07AtanPositive.hi = N3.frac (37042001615896441691004050772354891358780314062013348304289429305568686205222186418077549899326043162711239724443221516608017236947393573271729383605709294969574767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_48bbe00d2108040b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1518517077941 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (37042001615872047966819336212721573027944253748436239124071923044501338513256835957293990761318342051828383771566127255683888572866795009614283430666425011201616529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8284492901998404885699727098837309824394021487793828845960268029580279046084074637094350946823194847007081290339877141636737970927063165018856536928423523337109504 rfl
  have hInt13 : (37042001615872047966819336212721573027944253748436239124071923044501338513256835957293990761318342051828383771566127255683888572866795009614283430666425011201616529 : Int) * 1099511627776 < ((1518517077941 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18536484013167280779923756028000072729173026267703841421230803527717402757645238709447852653582497413905700255750012638088423403064624764443927463071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS003G010082P07AtanPositive.lo) = N3.frac (1518517077941) 1099511627776 := root129_rdn_cert (1518517077941 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1518517077943 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (37042001615896441691004050772354891358780314062013348304289429305568686205222186418077549899326043162711239724443221516608017236947393573271729383605709294969574767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8284699372687003180433103593935897650907281765719405416400272428061718968797521540159025396909919785719761037926364839630805784341331014572027079050480458705928191 rfl
  have hInt17 : (37042001615896441691004050772354891358780314062013348304289429305568686205222186418077549899326043162711239724443221516608017236947393573271729383605709294969574767 : Int) * 1099511627776 ≤ (1518517077943 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18536277542478682485190379532901484902659765989778264850790799129235962834931791806383178203495772475193020508163524940094355589650356914890756920949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS003G010082P07AtanPositive.hi) = N3.frac (1518517077943) 1099511627776 := root129_rup_cert (1518517077943 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082P07AtanValue.lo = N3.frac (1518517077941) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G010082P07AtanValue.hi = N3.frac (1518517077943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1518517077941 : Int) * 1099511627776 = (1518517077941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082P07AtanPositive.lo) = q11EdgeS003G010082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1518517077943 : Int) * 1099511627776 = (1518517077943 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082P07AtanPositive.hi) = q11EdgeS003G010082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082P07 : EV := ⟨⟨((-169183818021 : Rat) / 274877906944), ((-676735272081 : Rat) / 1099511627776)⟩, ⟨((267772229663 : Rat) / 1099511627776), ((8367882177 : Rat) / 34359738368)⟩, ⟨((1518517077941 : Rat) / 1099511627776), ((1518517077943 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G010082P07AtU_exact : edge q11EdgeS003G010082P07U q11EdgeS003G010082Y = q11EdgeS003G010082P07 := by
  refine q11Edge082_exact q11EdgeS003G010082P07U q11EdgeS003G010082Y q11EdgeS003G010082P07LogArgument q11EdgeS003G010082P07AtanArgument q11EdgeS003G010082P07LogValue q11EdgeS003G010082P07AtanValue q11EdgeS003G010082P07
    q11EdgeS003G010082P07LogArgument_exact q11EdgeS003G010082P07AtanArgument_exact q11EdgeS003G010082P07LogValue_exact q11EdgeS003G010082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P07U = N3.frac (49492438758234759323) (39503410242915025625) := rfl
  have hBridge5 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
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
  have hInt17 : 0 < (39503410242915025625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39503410242915025624 rfl
  have hInt18 : (0 : Int) * 39503410242915025625 ≤ (49492438758234759323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49492438758234759323 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082P07LogValue.lo = N3.frac (267772229663) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G010082P07LogValue.hi = N3.frac (8367882177) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (267772229663 : Int) * (1099511627776 : Int) = (267772229663 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.lo) = N3.frac (267772229663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (8367882177 : Int) * (34359738368 : Int) = (8367882177 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.hi) = N3.frac (8367882177) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082P07AtanValue.lo = N3.frac (1518517077941) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G010082P07AtanValue.hi = N3.frac (1518517077943) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((267772229663 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-831739398113 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.lo) - (1 : Rat)) = N3.frac (-831739398113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39503410242915025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43434458898890611396192501760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49492438758234759323 : Int) * (-831739398113 : Int) * (43434458898890611396192501760000 : Int) = (-41164811223918691841667435357499 : Int) * 39503410242915025625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.lo) - (1 : Rat))) = N3.frac (-41164811223918691841667435357499) (43434458898890611396192501760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (1518517077941 : Int) * (2171722944944530569809625088 : Int) = (721573007247822018889140625 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082P07AtanValue.lo) = N3.frac (721573007247822018889140625) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43434458898890611396192501760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43434458898890611396192501760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41164811223918691841667435357499 : Int) * 2171722944944530569809625088 + (721573007247822018889140625 : Int) * 43434458898890611396192501760000) * (43434458898890611396192501760000 : Int) = (-26733351078962251463884622857499 : Int) * 43434458898890611396192501760000 * 2171722944944530569809625088 := rfl
  have hBridge57 : ((q11EdgeS003G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P07AtanValue.lo)) = N3.frac (-26733351078962251463884622857499) (43434458898890611396192501760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((8367882177 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-25991856191 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.hi) - (1 : Rat)) = N3.frac (-25991856191) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39503410242915025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1357326840590331606131015680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49492438758234759323 : Int) * (-25991856191 : Int) * (1357326840590331606131015680000 : Int) = (-1286400350745912481340912518693 : Int) * 39503410242915025625 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS003G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1286400350745912481340912518693) (1357326840590331606131015680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (1518517077943 : Int) * (2171722944944530569809625088 : Int) = (721573007248772384239296875 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082P07AtanValue.hi) = N3.frac (721573007248772384239296875) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1357326840590331606131015680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (678663420295165803065507840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1286400350745912481340912518693 : Int) * 2171722944944530569809625088 + (721573007248772384239296875 : Int) * 1357326840590331606131015680000) * (678663420295165803065507840000 : Int) = (-417708610607714870595675985909 : Int) * 1357326840590331606131015680000 * 2171722944944530569809625088 := rfl
  have hBridge77 : ((q11EdgeS003G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P07AtanValue.hi)) = N3.frac (-417708610607714870595675985909) (678663420295165803065507840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43434458898890611396192501760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-676735272084 : Int) * 43434458898890611396192501760000 ≤ (-26733351078962251463884622857499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24981933041823245889666889547776 rfl
  have hInt80 : (-26733351078962251463884622857499 : Int) * 1099511627776 < ((-676735272084 : Int)+1) * 43434458898890611396192501760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18452525857067365506525612212223 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P07AtanValue.lo))) = N3.frac (-676735272084) 1099511627776 := root129_rdn_cert (-676735272084 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (678663420295165803065507840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-676735272081 : Int)-1) * 678663420295165803065507840000 < (-417708610607714870595675985909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209832534505575758025893871615 rfl
  have hInt84 : (-417708610607714870595675985909 : Int) * 1099511627776 ≤ (-676735272081 : Int) * 678663420295165803065507840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468830885789590045039613968384 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P07AtanValue.hi))) = N3.frac (-676735272081) 1099511627776 := root129_rup_cert (-676735272081 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082P07.g.lo = N3.frac (-169183818021) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-676735272084 : Int) * 274877906944 = (-169183818021 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P07AtanValue.lo))) = q11EdgeS003G010082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082P07.g.hi = N3.frac (-676735272081) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-676735272081 : Int) * 1099511627776 = (-676735272081 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P07AtanValue.hi))) = q11EdgeS003G010082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082P07.l.lo = N3.frac (267772229663) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (267772229663 : Int) * 1099511627776 = (267772229663 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.lo) = q11EdgeS003G010082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082P07.l.hi = N3.frac (8367882177) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (8367882177 : Int) * 34359738368 = (8367882177 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P07LogValue.hi) = q11EdgeS003G010082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082P07.a.lo = N3.frac (1518517077941) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1518517077941 : Int) * 1099511627776 = (1518517077941 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G010082P07AtanValue.lo = q11EdgeS003G010082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082P07.a.hi = N3.frac (1518517077943) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1518517077943 : Int) * 1099511627776 = (1518517077943 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G010082P07AtanValue.hi = q11EdgeS003G010082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082P07_exact : edge (q11EdgeS003G010082X - pinnedEdge 7) q11EdgeS003G010082Y = q11EdgeS003G010082P07 := by
  rw [q11EdgeS003G010082P07U_exact]
  exact q11EdgeS003G010082P07AtU_exact

end Li2Lean.P0.Q11Data
end
