/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G026.Coordinates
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
def q11EdgeS000G026082P07U : Rat := ((32021826246296917843 : Rat) / 25010330735338050625)
def q11EdgeS000G026082P07LogArgument : Rat := ((1026751741377686937735916874961491772649 : Rat) / 625516643490995156097961196975062890625)
def q11EdgeS000G026082P07AtanArgument : Rat := ((32021826246296917843 : Rat) / 1163780576250000000)
theorem q11EdgeS000G026082P07U_exact : q11EdgeS000G026082X - pinnedEdge 7 = q11EdgeS000G026082P07U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25010330735338050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481267586588417798369 : Int) * 32 - (36 : Int) * 200082645882704405000) * (25010330735338050625 : Int) = (32021826246296917843 : Int) * 200082645882704405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G026082X - pinnedEdge 7) = N3.frac (32021826246296917843) (25010330735338050625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082P07U = N3.frac (32021826246296917843) (25010330735338050625) := rfl
  have hInt9 : (25010330735338050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25010330735338050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32021826246296917843 : Int) * 25010330735338050625 = (32021826246296917843 : Int) * 25010330735338050625 := rfl
  have hBridge12 : (q11EdgeS000G026082X - pinnedEdge 7) = q11EdgeS000G026082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G026082P07LogArgument_exact : q11EdgeS000G026082P07U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082P07LogArgument := by
  have hBridge1 : q11EdgeS000G026082P07U = N3.frac (32021826246296917843) (25010330735338050625) := rfl
  have hInt2 : (25010330735338050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25010330735338050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (625516643490995156097961196975062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32021826246296917843 : Int) * (32021826246296917843 : Int) * (625516643490995156097961196975062890625 : Int) = (1025397356148030155671854374961491772649 : Int) * 25010330735338050625 * 25010330735338050625 := rfl
  have hBridge6 : (q11EdgeS000G026082P07U * q11EdgeS000G026082P07U) = N3.frac (1025397356148030155671854374961491772649) (625516643490995156097961196975062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07U ^ 2) = (q11EdgeS000G026082P07U * q11EdgeS000G026082P07U) := pow_two q11EdgeS000G026082P07U
  have hBridge8 : (q11EdgeS000G026082P07U ^ 2) = N3.frac (1025397356148030155671854374961491772649) (625516643490995156097961196975062890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt10 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1862048922000000 : Int) * (1862048922000000 : Int) * (1601322607336947599610780664256161 : Int) = (3467226187921362084000000000000 : Int) * 40016529176540881 * 40016529176540881 := rfl
  have hBridge14 : (q11EdgeS000G026082Y * q11EdgeS000G026082Y) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G026082Y ^ 2) = (q11EdgeS000G026082Y * q11EdgeS000G026082Y) := pow_two q11EdgeS000G026082Y
  have hBridge16 : (q11EdgeS000G026082Y ^ 2) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := hBridge15.trans hBridge14
  have hInt17 : (625516643490995156097961196975062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625516643490995156097961196975062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1025397356148030155671854374961491772649 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 625516643490995156097961196975062890625) * (625516643490995156097961196975062890625 : Int) = (1026751741377686937735916874961491772649 : Int) * 625516643490995156097961196975062890625 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082P07U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (1026751741377686937735916874961491772649) (625516643490995156097961196975062890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082P07LogArgument = N3.frac (1026751741377686937735916874961491772649) (625516643490995156097961196975062890625) := rfl
  have hInt23 : (625516643490995156097961196975062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (625516643490995156097961196975062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1026751741377686937735916874961491772649 : Int) * 625516643490995156097961196975062890625 = (1026751741377686937735916874961491772649 : Int) * 625516643490995156097961196975062890625 := rfl
  have hBridge26 : ((q11EdgeS000G026082P07U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082P07AtanArgument_exact : q11EdgeS000G026082P07U / q11EdgeS000G026082Y = q11EdgeS000G026082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G026082P07U = N3.frac (32021826246296917843) (25010330735338050625) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (25010330735338050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1163780576250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32021826246296917843 : Int) * 40016529176540881 * (1163780576250000000 : Int) = (32021826246296917843 : Int) * 25010330735338050625 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082P07U / q11EdgeS000G026082Y) = N3.frac (32021826246296917843) (1163780576250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082P07AtanArgument = N3.frac (32021826246296917843) (1163780576250000000) := rfl
  have hInt10 : (1163780576250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1163780576250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32021826246296917843 : Int) * 1163780576250000000 = (32021826246296917843 : Int) * 1163780576250000000 := rfl
  have hBridge13 : (q11EdgeS000G026082P07U / q11EdgeS000G026082Y) = q11EdgeS000G026082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082P07LogK : Int := 1
def q11EdgeS000G026082P07LogDown : Rat := ((902394436847 : Rat) / 1099511627776)
def q11EdgeS000G026082P07LogUp : Rat := ((56399652303 : Rat) / 68719476736)
def q11EdgeS000G026082P07LogY : Rat := ((-197117190929 : Rat) / 2001906064623)
theorem q11EdgeS000G026082P07LogK_exact : logRed q11EdgeS000G026082P07LogArgument = q11EdgeS000G026082P07LogK := by
  have hBridge1 : q11EdgeS000G026082P07LogArgument = N3.frac (1026751741377686937735916874961491772649) (625516643490995156097961196975062890625) := rfl
  have hInt2 : (625516643490995156097961196975062890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-32064306255188160995439613159894107651 : Int) * 1026751741377686937735916874961491772649 + (52631824630347898312765359319665116860 : Int) * 625516643490995156097961196975062890625 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082P07LogArgument.num = (1026751741377686937735916874961491772649 : Int) ∧ q11EdgeS000G026082P07LogArgument.den = (625516643490995156097961196975062890625 : Nat) := N3.canonical hInt2 (-32064306255188160995439613159894107651) (52631824630347898312765359319665116860) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1026751741377686937735916874961491772649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1026751741377686937735916874961491772649 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1026751741377686937735916874961491772649 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 625516643490995156097961196975062890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (625516643490995156097961196975062890625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 625516643490995156097961196975062890625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (625516643490995156097961196975062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1251033286981990312195922393950125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1026751741377686937735916874961491772649 : Int) * 1 * (1251033286981990312195922393950125781250 : Int) = (1026751741377686937735916874961491772649 : Int) * 625516643490995156097961196975062890625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082P07LogArgument / pow2z (1 : Int)) = N3.frac (1026751741377686937735916874961491772649) (1251033286981990312195922393950125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1251033286981990312195922393950125781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251033286981990312195922393950125781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1026751741377686937735916874961491772649 : Int) * 3 ≤ (4 : Int) * 1251033286981990312195922393950125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1923877923794900435575938950916027807053 rfl
  have hBridge42 : (q11EdgeS000G026082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1251033286981990312195922393950125781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251033286981990312195922393950125781249 rfl
  have hInt45 : (2 : Int) * 1251033286981990312195922393950125781250 ≤ (1026751741377686937735916874961491772649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 578188650169080188815905836984223755447 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G026082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1026751741377686937735916874961491772649 : Int) - (Nat.log2 625516643490995156097961196975062890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G026082P07LogDown_exact : rdn (q11EdgeS000G026082P07LogArgument / pow2z q11EdgeS000G026082P07LogK) = q11EdgeS000G026082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P07LogArgument = N3.frac (1026751741377686937735916874961491772649) (625516643490995156097961196975062890625) := rfl
  have hInt10 : (625516643490995156097961196975062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251033286981990312195922393950125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1026751741377686937735916874961491772649 : Int) * 1 * (1251033286981990312195922393950125781250 : Int) = (1026751741377686937735916874961491772649 : Int) * 625516643490995156097961196975062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P07LogArgument / pow2z q11EdgeS000G026082P07LogK) = N3.frac (1026751741377686937735916874961491772649) (1251033286981990312195922393950125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1251033286981990312195922393950125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902394436847 : Int) * 1251033286981990312195922393950125781250 ≤ (1026751741377686937735916874961491772649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1058653710501618590397042086624043779874 rfl
  have hInt18 : (1026751741377686937735916874961491772649 : Int) * 1099511627776 < ((902394436847 : Int)+1) * 1251033286981990312195922393950125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192379576480371721798880307326082001375 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082P07LogArgument / pow2z q11EdgeS000G026082P07LogK)) = N3.frac (902394436847) 1099511627776 := root129_rdn_cert (902394436847 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P07LogDown = N3.frac (902394436847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902394436847 : Int) * 1099511627776 = (902394436847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082P07LogArgument / pow2z q11EdgeS000G026082P07LogK)) = q11EdgeS000G026082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P07LogUp_exact : rup (q11EdgeS000G026082P07LogArgument / pow2z q11EdgeS000G026082P07LogK) = q11EdgeS000G026082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P07LogArgument = N3.frac (1026751741377686937735916874961491772649) (625516643490995156097961196975062890625) := rfl
  have hInt10 : (625516643490995156097961196975062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251033286981990312195922393950125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1026751741377686937735916874961491772649 : Int) * 1 * (1251033286981990312195922393950125781250 : Int) = (1026751741377686937735916874961491772649 : Int) * 625516643490995156097961196975062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P07LogArgument / pow2z q11EdgeS000G026082P07LogK) = N3.frac (1026751741377686937735916874961491772649) (1251033286981990312195922393950125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1251033286981990312195922393950125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902394436848 : Int)-1) * 1251033286981990312195922393950125781250 < (1026751741377686937735916874961491772649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1058653710501618590397042086624043779873 rfl
  have hInt18 : (1026751741377686937735916874961491772649 : Int) * 1099511627776 ≤ (902394436848 : Int) * 1251033286981990312195922393950125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192379576480371721798880307326082001376 rfl
  have hBridge19 : (rup (q11EdgeS000G026082P07LogArgument / pow2z q11EdgeS000G026082P07LogK)) = N3.frac (902394436848) 1099511627776 := root129_rup_cert (902394436848 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082P07LogUp = N3.frac (56399652303) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902394436848 : Int) * 68719476736 = (56399652303 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082P07LogArgument / pow2z q11EdgeS000G026082P07LogK)) = q11EdgeS000G026082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082P07LogY_exact : logCoordinate q11EdgeS000G026082P07LogDown = q11EdgeS000G026082P07LogY := by
  have hBridge1 : q11EdgeS000G026082P07LogDown = N3.frac (902394436847) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902394436847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197117190929 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082P07LogDown - (1 : Rat)) = N3.frac (-197117190929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902394436847 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001906064623 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082P07LogDown + (1 : Rat)) = N3.frac (2001906064623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197117190929 : Int) * 1099511627776 * (2001906064623 : Int) = (-197117190929 : Int) * 1099511627776 * (2001906064623 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082P07LogDown - (1 : Rat)) / (q11EdgeS000G026082P07LogDown + (1 : Rat))) = N3.frac (-197117190929) (2001906064623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082P07LogDown = ((q11EdgeS000G026082P07LogDown - (1 : Rat)) / (q11EdgeS000G026082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082P07LogDown = N3.frac (-197117190929) (2001906064623) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt23 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197117190929 : Int) * 2001906064623 = (-197117190929 : Int) * 2001906064623 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082P07LogDown = q11EdgeS000G026082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082P07LogH0 : Rat := ((133102403769009208691195298667104936698370133018413100487522825750868277206248499025319254527114286853908534895065945181350276 : Rat) / 132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955)
def q11EdgeS000G026082P07LogH1 : Rat := ((11099524132007490637516386430370393364133910811598184792598759951474022664928059474130641714362069081 : Rat) / 33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395)
def q11EdgeS000G026082P07LogH2 : Rat := ((1663610152716298131337099162320693213007358363060888928379261555169473132576 : Rat) / 8260410806873085010192212839246519655806792177363903837941484867436751111755)
def q11EdgeS000G026082P07LogH3 : Rat := ((59338236378200747235514328592916104523236063957245 : Rat) / 412234420477999257903035474575493775686978434531119)
def q11EdgeS000G026082P07LogH4 : Rat := ((1645689018146499116014844 : Rat) / 14694635602439272524484473)
def q11EdgeS000G026082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P07LogP1 : Rat := ((38855186959739839883041 : Rat) / 4007627891574347052132129)
def q11EdgeS000G026082P07LogP2 : Rat := ((1509725553676336901632112859977176120559407681 : Rat) / 16061081317324646411806576931512744507284874072641)
def q11EdgeS000G026082P07LogP3 : Rat := ((58660668645990815264242447473474181337541335102519762373203277037921 : Rat) / 64366837456153909170328931214907945369923055927510938996946635330675982689)
def q11EdgeS000G026082P07LogP4 : Rat := ((2279271247423322015119127984684233878977879985069574605307818069758474012748492393561797761 : Rat) / 257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881)
def q11EdgeS000G026082P07LogP5 : Rat := ((88561510450592619687426727234236212029238000277682134388613913747062571598418637189943542479204437395903935671201 : Rat) / 1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649)
def q11EdgeS000G026082P07LogP6 : Rat := ((3441074045994729907834250371258428587819242003615311566241549855339463818516611651793929470643409227969466347446137781447211935672002241 : Rat) / 4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721)
theorem q11EdgeS000G026082P07LogH6_exact : hsum (q11EdgeS000G026082P07LogY ^ 2) 6 0 = q11EdgeS000G026082P07LogH6 := by
  have hBridge1 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt2 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge6 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge8 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082P07LogH5_exact : hsum (q11EdgeS000G026082P07LogY ^ 2) 5 1 = q11EdgeS000G026082P07LogH5 := by
  have hBridge1 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt2 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge6 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge8 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38855186959739839883041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4007627891574347052132129 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH6)) = q11EdgeS000G026082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 5 0 q11EdgeS000G026082P07LogH6 q11EdgeS000G026082P07LogH5 q11EdgeS000G026082P07LogH6_exact hBridge32
theorem q11EdgeS000G026082P07LogH4_exact : hsum (q11EdgeS000G026082P07LogY ^ 2) 4 2 = q11EdgeS000G026082P07LogH4 := by
  have hBridge1 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt2 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge6 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge8 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P07LogH4 = N3.frac (1645689018146499116014844) (14694635602439272524484473) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44083906807317817573453419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38855186959739839883041 : Int) * (1 : Int) * (44083906807317817573453419 : Int) = (38855186959739839883041 : Int) * 4007627891574347052132129 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH5) = N3.frac (38855186959739839883041) (44083906807317817573453419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44083906807317817573453419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14694635602439272524484473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44083906807317817573453419 + (38855186959739839883041 : Int) * 9) * (14694635602439272524484473 : Int) = (1645689018146499116014844 : Int) * 9 * 44083906807317817573453419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH5)) = N3.frac (1645689018146499116014844) (14694635602439272524484473) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14694635602439272524484473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14694635602439272524484473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1645689018146499116014844 : Int) * 14694635602439272524484473 = (1645689018146499116014844 : Int) * 14694635602439272524484473 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH5)) = q11EdgeS000G026082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 4 1 q11EdgeS000G026082P07LogH5 q11EdgeS000G026082P07LogH4 q11EdgeS000G026082P07LogH5_exact hBridge32
theorem q11EdgeS000G026082P07LogH3_exact : hsum (q11EdgeS000G026082P07LogY ^ 2) 3 3 = q11EdgeS000G026082P07LogH3 := by
  have hBridge1 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt2 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge6 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge8 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P07LogH3 = N3.frac (59338236378200747235514328592916104523236063957245) (412234420477999257903035474575493775686978434531119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P07LogH4 = N3.frac (1645689018146499116014844) (14694635602439272524484473) := rfl
  have hInt19 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14694635602439272524484473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58890631496857036843290782082213396526711204933017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38855186959739839883041 : Int) * (1645689018146499116014844 : Int) * (58890631496857036843290782082213396526711204933017 : Int) = (63943554477672913174792358671815428074979860604 : Int) * 4007627891574347052132129 * 14694635602439272524484473 := rfl
  have hBridge23 : ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH4) = N3.frac (63943554477672913174792358671815428074979860604) (58890631496857036843290782082213396526711204933017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58890631496857036843290782082213396526711204933017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (412234420477999257903035474575493775686978434531119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58890631496857036843290782082213396526711204933017 + (63943554477672913174792358671815428074979860604 : Int) * 7) * (412234420477999257903035474575493775686978434531119 : Int) = (59338236378200747235514328592916104523236063957245 : Int) * 7 * 58890631496857036843290782082213396526711204933017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH4)) = N3.frac (59338236378200747235514328592916104523236063957245) (412234420477999257903035474575493775686978434531119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (412234420477999257903035474575493775686978434531119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (412234420477999257903035474575493775686978434531119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59338236378200747235514328592916104523236063957245 : Int) * 412234420477999257903035474575493775686978434531119 = (59338236378200747235514328592916104523236063957245 : Int) * 412234420477999257903035474575493775686978434531119 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH4)) = q11EdgeS000G026082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 3 2 q11EdgeS000G026082P07LogH4 q11EdgeS000G026082P07LogH3 q11EdgeS000G026082P07LogH4_exact hBridge32
theorem q11EdgeS000G026082P07LogH2_exact : hsum (q11EdgeS000G026082P07LogY ^ 2) 2 4 = q11EdgeS000G026082P07LogH2 := by
  have hBridge1 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt2 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge6 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge8 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P07LogH2 = N3.frac (1663610152716298131337099162320693213007358363060888928379261555169473132576) (8260410806873085010192212839246519655806792177363903837941484867436751111755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P07LogH3 = N3.frac (59338236378200747235514328592916104523236063957245) (412234420477999257903035474575493775686978434531119) := rfl
  have hInt19 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (412234420477999257903035474575493775686978434531119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1652082161374617002038442567849303931161358435472780767588296973487350222351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38855186959739839883041 : Int) * (59338236378200747235514328592916104523236063957245 : Int) * (1652082161374617002038442567849303931161358435472780767588296973487350222351 : Int) = (2305598268336225859731318894277856369199985517621632158192916336424582045 : Int) * 4007627891574347052132129 * 412234420477999257903035474575493775686978434531119 := rfl
  have hBridge23 : ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH3) = N3.frac (2305598268336225859731318894277856369199985517621632158192916336424582045) (1652082161374617002038442567849303931161358435472780767588296973487350222351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1652082161374617002038442567849303931161358435472780767588296973487350222351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8260410806873085010192212839246519655806792177363903837941484867436751111755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1652082161374617002038442567849303931161358435472780767588296973487350222351 + (2305598268336225859731318894277856369199985517621632158192916336424582045 : Int) * 5) * (8260410806873085010192212839246519655806792177363903837941484867436751111755 : Int) = (1663610152716298131337099162320693213007358363060888928379261555169473132576 : Int) * 5 * 1652082161374617002038442567849303931161358435472780767588296973487350222351 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH3)) = N3.frac (1663610152716298131337099162320693213007358363060888928379261555169473132576) (8260410806873085010192212839246519655806792177363903837941484867436751111755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8260410806873085010192212839246519655806792177363903837941484867436751111755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8260410806873085010192212839246519655806792177363903837941484867436751111755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1663610152716298131337099162320693213007358363060888928379261555169473132576 : Int) * 8260410806873085010192212839246519655806792177363903837941484867436751111755 = (1663610152716298131337099162320693213007358363060888928379261555169473132576 : Int) * 8260410806873085010192212839246519655806792177363903837941484867436751111755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH3)) = q11EdgeS000G026082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 2 3 q11EdgeS000G026082P07LogH3 q11EdgeS000G026082P07LogH2 q11EdgeS000G026082P07LogH3_exact hBridge32
theorem q11EdgeS000G026082P07LogH1_exact : hsum (q11EdgeS000G026082P07LogY ^ 2) 1 5 = q11EdgeS000G026082P07LogH1 := by
  have hBridge1 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt2 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge6 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge8 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P07LogH1 = N3.frac (11099524132007490637516386430370393364133910811598184792598759951474022664928059474130641714362069081) (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P07LogH2 = N3.frac (1663610152716298131337099162320693213007358363060888928379261555169473132576) (8260410806873085010192212839246519655806792177363903837941484867436751111755) := rfl
  have hInt19 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8260410806873085010192212839246519655806792177363903837941484867436751111755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38855186959739839883041 : Int) * (1663610152716298131337099162320693213007358363060888928379261555169473132576 : Int) * (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 : Int) = (64639883511913110720296770762635749407078880580288445324108709864004576190434404047722619727043616 : Int) * 4007627891574347052132129 * 8260410806873085010192212839246519655806792177363903837941484867436751111755 := rfl
  have hBridge23 : ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH2) = N3.frac (64639883511913110720296770762635749407078880580288445324108709864004576190434404047722619727043616) (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 + (64639883511913110720296770762635749407078880580288445324108709864004576190434404047722619727043616 : Int) * 3) * (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 : Int) = (11099524132007490637516386430370393364133910811598184792598759951474022664928059474130641714362069081 : Int) * 3 * 33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH2)) = N3.frac (11099524132007490637516386430370393364133910811598184792598759951474022664928059474130641714362069081) (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11099524132007490637516386430370393364133910811598184792598759951474022664928059474130641714362069081 : Int) * 33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 = (11099524132007490637516386430370393364133910811598184792598759951474022664928059474130641714362069081 : Int) * 33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH2)) = q11EdgeS000G026082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 1 4 q11EdgeS000G026082P07LogH2 q11EdgeS000G026082P07LogH1 q11EdgeS000G026082P07LogH2_exact hBridge32
theorem q11EdgeS000G026082P07LogH0_exact : hsum (q11EdgeS000G026082P07LogY ^ 2) 0 6 = q11EdgeS000G026082P07LogH0 := by
  have hBridge1 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt2 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge6 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge8 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082P07LogH0 = N3.frac (133102403769009208691195298667104936698370133018413100487522825750868277206248499025319254527114286853908534895065945181350276) (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082P07LogH1 = N3.frac (11099524132007490637516386430370393364133910811598184792598759951474022664928059474130641714362069081) (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395) := rfl
  have hInt19 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38855186959739839883041 : Int) * (11099524132007490637516386430370393364133910811598184792598759951474022664928059474130641714362069081 : Int) * (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 : Int) = (431274085313295115344776473095928295645162261013308890800570183809329089682523338916387466456202375491436223597813802355321 : Int) * 4007627891574347052132129 * 33104652745486732580388268978823272844180495793053689041823953724830054266212875210248757283905076395 := rfl
  have hBridge23 : ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH1) = N3.frac (431274085313295115344776473095928295645162261013308890800570183809329089682523338916387466456202375491436223597813802355321) (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 + (431274085313295115344776473095928295645162261013308890800570183809329089682523338916387466456202375491436223597813802355321 : Int) * 1) * (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 : Int) = (133102403769009208691195298667104936698370133018413100487522825750868277206248499025319254527114286853908534895065945181350276 : Int) * 1 * 132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH1)) = N3.frac (133102403769009208691195298667104936698370133018413100487522825750868277206248499025319254527114286853908534895065945181350276) (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133102403769009208691195298667104936698370133018413100487522825750868277206248499025319254527114286853908534895065945181350276 : Int) * 132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 = (133102403769009208691195298667104936698370133018413100487522825750868277206248499025319254527114286853908534895065945181350276 : Int) * 132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082P07LogY ^ 2) * q11EdgeS000G026082P07LogH1)) = q11EdgeS000G026082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 0 5 q11EdgeS000G026082P07LogH1 q11EdgeS000G026082P07LogH0 q11EdgeS000G026082P07LogH1_exact hBridge32
theorem q11EdgeS000G026082P07LogP0_exact : (q11EdgeS000G026082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P07LogP0 := by
  have hBridge1 : q11EdgeS000G026082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082P07LogP1_exact : (q11EdgeS000G026082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P07LogP1 := by
  have hBridge1 : q11EdgeS000G026082P07LogP1 = N3.frac (38855186959739839883041) (4007627891574347052132129) := rfl
  have hBridge2 : q11EdgeS000G026082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt4 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge8 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge10 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38855186959739839883041 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 1 * 4007627891574347052132129 := rfl
  have hBridge15 : (q11EdgeS000G026082P07LogP0 * (q11EdgeS000G026082P07LogY ^ 2)) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38855186959739839883041 : Int) * 4007627891574347052132129 = (38855186959739839883041 : Int) * 4007627891574347052132129 := rfl
  have hBridge19 : (q11EdgeS000G026082P07LogP0 * (q11EdgeS000G026082P07LogY ^ 2)) = q11EdgeS000G026082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 0 q11EdgeS000G026082P07LogP0 q11EdgeS000G026082P07LogP1 q11EdgeS000G026082P07LogP0_exact hBridge19
theorem q11EdgeS000G026082P07LogP2_exact : (q11EdgeS000G026082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P07LogP2 := by
  have hBridge1 : q11EdgeS000G026082P07LogP2 = N3.frac (1509725553676336901632112859977176120559407681) (16061081317324646411806576931512744507284874072641) := rfl
  have hBridge2 : q11EdgeS000G026082P07LogP1 = N3.frac (38855186959739839883041) (4007627891574347052132129) := rfl
  have hBridge3 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt4 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge8 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge10 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge9.trans hBridge8
  have hInt11 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16061081317324646411806576931512744507284874072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38855186959739839883041 : Int) * (38855186959739839883041 : Int) * (16061081317324646411806576931512744507284874072641 : Int) = (1509725553676336901632112859977176120559407681 : Int) * 4007627891574347052132129 * 4007627891574347052132129 := rfl
  have hBridge15 : (q11EdgeS000G026082P07LogP1 * (q11EdgeS000G026082P07LogY ^ 2)) = N3.frac (1509725553676336901632112859977176120559407681) (16061081317324646411806576931512744507284874072641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16061081317324646411806576931512744507284874072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16061081317324646411806576931512744507284874072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1509725553676336901632112859977176120559407681 : Int) * 16061081317324646411806576931512744507284874072641 = (1509725553676336901632112859977176120559407681 : Int) * 16061081317324646411806576931512744507284874072641 := rfl
  have hBridge19 : (q11EdgeS000G026082P07LogP1 * (q11EdgeS000G026082P07LogY ^ 2)) = q11EdgeS000G026082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 1 q11EdgeS000G026082P07LogP1 q11EdgeS000G026082P07LogP2 q11EdgeS000G026082P07LogP1_exact hBridge19
theorem q11EdgeS000G026082P07LogP3_exact : (q11EdgeS000G026082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P07LogP3 := by
  have hBridge1 : q11EdgeS000G026082P07LogP3 = N3.frac (58660668645990815264242447473474181337541335102519762373203277037921) (64366837456153909170328931214907945369923055927510938996946635330675982689) := rfl
  have hBridge2 : q11EdgeS000G026082P07LogP2 = N3.frac (1509725553676336901632112859977176120559407681) (16061081317324646411806576931512744507284874072641) := rfl
  have hBridge3 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt4 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge8 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge10 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge9.trans hBridge8
  have hInt11 : (16061081317324646411806576931512744507284874072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64366837456153909170328931214907945369923055927510938996946635330675982689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1509725553676336901632112859977176120559407681 : Int) * (38855186959739839883041 : Int) * (64366837456153909170328931214907945369923055927510938996946635330675982689 : Int) = (58660668645990815264242447473474181337541335102519762373203277037921 : Int) * 16061081317324646411806576931512744507284874072641 * 4007627891574347052132129 := rfl
  have hBridge15 : (q11EdgeS000G026082P07LogP2 * (q11EdgeS000G026082P07LogY ^ 2)) = N3.frac (58660668645990815264242447473474181337541335102519762373203277037921) (64366837456153909170328931214907945369923055927510938996946635330675982689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64366837456153909170328931214907945369923055927510938996946635330675982689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64366837456153909170328931214907945369923055927510938996946635330675982689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58660668645990815264242447473474181337541335102519762373203277037921 : Int) * 64366837456153909170328931214907945369923055927510938996946635330675982689 = (58660668645990815264242447473474181337541335102519762373203277037921 : Int) * 64366837456153909170328931214907945369923055927510938996946635330675982689 := rfl
  have hBridge19 : (q11EdgeS000G026082P07LogP2 * (q11EdgeS000G026082P07LogY ^ 2)) = q11EdgeS000G026082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 2 q11EdgeS000G026082P07LogP2 q11EdgeS000G026082P07LogP3 q11EdgeS000G026082P07LogP2_exact hBridge19
theorem q11EdgeS000G026082P07LogP4_exact : (q11EdgeS000G026082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P07LogP4 := by
  have hBridge1 : q11EdgeS000G026082P07LogP4 = N3.frac (2279271247423322015119127984684233878977879985069574605307818069758474012748492393561797761) (257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881) := rfl
  have hBridge2 : q11EdgeS000G026082P07LogP3 = N3.frac (58660668645990815264242447473474181337541335102519762373203277037921) (64366837456153909170328931214907945369923055927510938996946635330675982689) := rfl
  have hBridge3 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt4 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge8 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge10 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge9.trans hBridge8
  have hInt11 : (64366837456153909170328931214907945369923055927510938996946635330675982689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58660668645990815264242447473474181337541335102519762373203277037921 : Int) * (38855186959739839883041 : Int) * (257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881 : Int) = (2279271247423322015119127984684233878977879985069574605307818069758474012748492393561797761 : Int) * 64366837456153909170328931214907945369923055927510938996946635330675982689 * 4007627891574347052132129 := rfl
  have hBridge15 : (q11EdgeS000G026082P07LogP3 * (q11EdgeS000G026082P07LogY ^ 2)) = N3.frac (2279271247423322015119127984684233878977879985069574605307818069758474012748492393561797761) (257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2279271247423322015119127984684233878977879985069574605307818069758474012748492393561797761 : Int) * 257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881 = (2279271247423322015119127984684233878977879985069574605307818069758474012748492393561797761 : Int) * 257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881 := rfl
  have hBridge19 : (q11EdgeS000G026082P07LogP3 * (q11EdgeS000G026082P07LogY ^ 2)) = q11EdgeS000G026082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 3 q11EdgeS000G026082P07LogP3 q11EdgeS000G026082P07LogP4 q11EdgeS000G026082P07LogP3_exact hBridge19
theorem q11EdgeS000G026082P07LogP5_exact : (q11EdgeS000G026082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P07LogP5 := by
  have hBridge1 : q11EdgeS000G026082P07LogP5 = N3.frac (88561510450592619687426727234236212029238000277682134388613913747062571598418637189943542479204437395903935671201) (1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649) := rfl
  have hBridge2 : q11EdgeS000G026082P07LogP4 = N3.frac (2279271247423322015119127984684233878977879985069574605307818069758474012748492393561797761) (257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881) := rfl
  have hBridge3 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt4 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge8 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge10 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge9.trans hBridge8
  have hInt11 : (257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2279271247423322015119127984684233878977879985069574605307818069758474012748492393561797761 : Int) * (38855186959739839883041 : Int) * (1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649 : Int) = (88561510450592619687426727234236212029238000277682134388613913747062571598418637189943542479204437395903935671201 : Int) * 257958333081714799327700797237583944240367499686132641884342496557117305970489936703237069744714881 * 4007627891574347052132129 := rfl
  have hBridge15 : (q11EdgeS000G026082P07LogP4 * (q11EdgeS000G026082P07LogY ^ 2)) = N3.frac (88561510450592619687426727234236212029238000277682134388613913747062571598418637189943542479204437395903935671201) (1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88561510450592619687426727234236212029238000277682134388613913747062571598418637189943542479204437395903935671201 : Int) * 1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649 = (88561510450592619687426727234236212029238000277682134388613913747062571598418637189943542479204437395903935671201 : Int) * 1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649 := rfl
  have hBridge19 : (q11EdgeS000G026082P07LogP4 * (q11EdgeS000G026082P07LogY ^ 2)) = q11EdgeS000G026082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 4 q11EdgeS000G026082P07LogP4 q11EdgeS000G026082P07LogP5 q11EdgeS000G026082P07LogP4_exact hBridge19
theorem q11EdgeS000G026082P07LogP6_exact : (q11EdgeS000G026082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P07LogP6 := by
  have hBridge1 : q11EdgeS000G026082P07LogP6 = N3.frac (3441074045994729907834250371258428587819242003615311566241549855339463818516611651793929470643409227969466347446137781447211935672002241) (4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721) := rfl
  have hBridge2 : q11EdgeS000G026082P07LogP5 = N3.frac (88561510450592619687426727234236212029238000277682134388613913747062571598418637189943542479204437395903935671201) (1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649) := rfl
  have hBridge3 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hInt4 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge8 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge10 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge9.trans hBridge8
  have hInt11 : (1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88561510450592619687426727234236212029238000277682134388613913747062571598418637189943542479204437395903935671201 : Int) * (38855186959739839883041 : Int) * (4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721 : Int) = (3441074045994729907834250371258428587819242003615311566241549855339463818516611651793929470643409227969466347446137781447211935672002241 : Int) * 1033801010522305820071562510602667597943311460447271103351082510912147647661553057296645717355777281650003366271180244511649 * 4007627891574347052132129 := rfl
  have hBridge15 : (q11EdgeS000G026082P07LogP5 * (q11EdgeS000G026082P07LogY ^ 2)) = N3.frac (3441074045994729907834250371258428587819242003615311566241549855339463818516611651793929470643409227969466347446137781447211935672002241) (4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3441074045994729907834250371258428587819242003615311566241549855339463818516611651793929470643409227969466347446137781447211935672002241 : Int) * 4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721 = (3441074045994729907834250371258428587819242003615311566241549855339463818516611651793929470643409227969466347446137781447211935672002241 : Int) * 4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721 := rfl
  have hBridge19 : (q11EdgeS000G026082P07LogP5 * (q11EdgeS000G026082P07LogY ^ 2)) = q11EdgeS000G026082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07LogY ^ 2) 5 q11EdgeS000G026082P07LogP5 q11EdgeS000G026082P07LogP6 q11EdgeS000G026082P07LogP5_exact hBridge19
def q11EdgeS000G026082P07LogPositive : QI := ⟨((544893235799 : Rat) / 1099511627776), ((272446617901 : Rat) / 549755813888)⟩
theorem q11EdgeS000G026082P07LogPositive_exact : logPos q11EdgeS000G026082P07LogArgument q11EdgeS000G026082P07LogK = q11EdgeS000G026082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082P07LogArgument q11EdgeS000G026082P07LogK q11EdgeS000G026082P07LogDown q11EdgeS000G026082P07LogUp q11EdgeS000G026082P07LogY q11EdgeS000G026082P07LogH0 q11EdgeS000G026082P07LogP6 q11EdgeS000G026082P07LogPositive
    q11EdgeS000G026082P07LogDown_exact q11EdgeS000G026082P07LogUp_exact q11EdgeS000G026082P07LogY_exact q11EdgeS000G026082P07LogH0_exact q11EdgeS000G026082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P07LogDown = N3.frac (902394436847) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082P07LogUp = N3.frac (56399652303) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G026082P07LogY = N3.frac (-197117190929) (2001906064623) := rfl
  have hBridge7 : q11EdgeS000G026082P07LogH0 = N3.frac (133102403769009208691195298667104936698370133018413100487522825750868277206248499025319254527114286853908534895065945181350276) (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955) := rfl
  have hBridge8 : q11EdgeS000G026082P07LogP6 = N3.frac (3441074045994729907834250371258428587819242003615311566241549855339463818516611651793929470643409227969466347446137781447211935672002241) (4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902394436847 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902394436846 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001906064623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001906064622 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197117190929 : Int) * 1 < (0 : Int) * 2001906064623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197117190928 rfl
  have hBridge16 : q11EdgeS000G026082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G026082P07LogY) = N3.frac (197117190929) (2001906064623) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197117190929) (2001906064623))
  have hInt18 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197117190929 : Int) * (133102403769009208691195298667104936698370133018413100487522825750868277206248499025319254527114286853908534895065945181350276 : Int) * (265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965 : Int) = (-26236771936844637402741549888590903018851084393301662201393899825779499985593384094193525899801134489185563402813372896358069884318846404 : Int) * 2001906064623 * 132671129683695913575850522194009008402724970757399791596722255567058948116565975686402867060658084478417098671468131378994955 := rfl
  have hBridge22 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogH0) = N3.frac (-26236771936844637402741549888590903018851084393301662201393899825779499985593384094193525899801134489185563402813372896358069884318846404) (265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26236771936844637402741549888590903018851084393301662201393899825779499985593384094193525899801134489185563402813372896358069884318846404 : Int) * (265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965 : Int) = (-52473543873689274805483099777181806037702168786603324402787799651558999971186768188387051799602268978371126805626745792716139768637692808 : Int) * 1 * 265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogH0)) = N3.frac (-52473543873689274805483099777181806037702168786603324402787799651558999971186768188387051799602268978371126805626745792716139768637692808) (265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8294076525043153339485529216285512347266481089700704797500764177684866668260693945970446438029639216481500442873166765747228263141810902337755029695585791003183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197117190929 : Int) * (3441074045994729907834250371258428587819242003615311566241549855339463818516611651793929470643409227969466347446137781447211935672002241 : Int) * (8294076525043153339485529216285512347266481089700704797500764177684866668260693945970446438029639216481500442873166765747228263141810902337755029695585791003183 : Int) = (678294849725169702970350503316936801945677369766695878270657613767821419623026344524810060827976797265137784991780592609170549058585731658912871889 : Int) * 2001906064623 * 4143089764106937845035123955161079987218185606966509076102498395385753808244305974305817286358504705083980409785025243048146107580208557335827670721 := rfl
  have hBridge32 : ((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) = N3.frac (678294849725169702970350503316936801945677369766695878270657613767821419623026344524810060827976797265137784991780592609170549058585731658912871889) (8294076525043153339485529216285512347266481089700704797500764177684866668260693945970446438029639216481500442873166765747228263141810902337755029695585791003183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001906064623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197117190929 : Int) * (-197117190929 : Int) * (4007627891574347052132129 : Int) = (38855186959739839883041 : Int) * 2001906064623 * 2001906064623 := rfl
  have hBridge37 : (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) = N3.frac (38855186959739839883041) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G026082P07LogY ^ 2) = (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogY) := pow_two q11EdgeS000G026082P07LogY
  have hBridge39 : (q11EdgeS000G026082P07LogY ^ 2) = N3.frac (38855186959739839883041) (4007627891574347052132129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4007627891574347052132129 - (38855186959739839883041 : Int) * 1) * (4007627891574347052132129 : Int) = (3968772704614607212249088 : Int) * 1 * 4007627891574347052132129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2)) = N3.frac (3968772704614607212249088) (4007627891574347052132129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8294076525043153339485529216285512347266481089700704797500764177684866668260693945970446438029639216481500442873166765747228263141810902337755029695585791003183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4007627891574347052132129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8213662898140197012198138692413975464714097870085575740477380355543744174847072158243179783013277146081762126837545526832075954310996943028792079599855548235776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3968772704614607212249088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (678294849725169702970350503316936801945677369766695878270657613767821419623026344524810060827976797265137784991780592609170549058585731658912871889 : Int) * 4007627891574347052132129 * (8213662898140197012198138692413975464714097870085575740477380355543744174847072158243179783013277146081762126837545526832075954310996943028792079599855548235776 : Int) = (678294849725169702970350503316936801945677369766695878270657613767821419623026344524810060827976797265137784991780592609170549058585731658912871889 : Int) * 8294076525043153339485529216285512347266481089700704797500764177684866668260693945970446438029639216481500442873166765747228263141810902337755029695585791003183 * (3968772704614607212249088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) / ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2))) = N3.frac (678294849725169702970350503316936801945677369766695878270657613767821419623026344524810060827976797265137784991780592609170549058585731658912871889) (8213662898140197012198138692413975464714097870085575740477380355543744174847072158243179783013277146081762126837545526832075954310996943028792079599855548235776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8213662898140197012198138692413975464714097870085575740477380355543744174847072158243179783013277146081762126837545526832075954310996943028792079599855548235776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4106831449070098506099069346206987732357048935042787870238690177771872087423536079121589891506638573040881063418772763416037977155498471514396039799927774117888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (678294849725169702970350503316936801945677369766695878270657613767821419623026344524810060827976797265137784991780592609170549058585731658912871889 : Int) * (4106831449070098506099069346206987732357048935042787870238690177771872087423536079121589891506638573040881063418772763416037977155498471514396039799927774117888 : Int) = (678294849725169702970350503316936801945677369766695878270657613767821419623026344524810060827976797265137784991780592609170549058585731658912871889 : Int) * 1 * 8213662898140197012198138692413975464714097870085575740477380355543744174847072158243179783013277146081762126837545526832075954310996943028792079599855548235776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) / ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2)))) = N3.frac (678294849725169702970350503316936801945677369766695878270657613767821419623026344524810060827976797265137784991780592609170549058585731658912871889) (4106831449070098506099069346206987732357048935042787870238690177771872087423536079121589891506638573040881063418772763416037977155498471514396039799927774117888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G026082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G026082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G026082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G026082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((56399652303 : Int) * 1099511627776 - (902394436847 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G026082P07LogUp - q11EdgeS000G026082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902394436847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902394436847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902394436847 : Int) = (1 : Int) * 1099511627776 * (902394436847 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G026082P07LogUp - q11EdgeS000G026082P07LogDown) / q11EdgeS000G026082P07LogDown) = N3.frac (1) (902394436847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4106831449070098506099069346206987732357048935042787870238690177771872087423536079121589891506638573040881063418772763416037977155498471514396039799927774117888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-52473543873689274805483099777181806037702168786603324402787799651558999971186768188387051799602268978371126805626745792716139768637692808 : Int) * 4106831449070098506099069346206987732357048935042787870238690177771872087423536079121589891506638573040881063418772763416037977155498471514396039799927774117888 - (678294849725169702970350503316936801945677369766695878270657613767821419623026344524810060827976797265137784991780592609170549058585731658912871889 : Int) * 265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965) * (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 : Int) = (-312383352960703697731036107387489022240438722286440535755432434024895943538526143152734018765152136237099843545283436302823662896262683524210047610980316838915921 : Int) * 265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965 * 4106831449070098506099069346206987732357048935042787870238690177771872087423536079121589891506638573040881063418772763416037977155498471514396039799927774117888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) / ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2))))) = N3.frac (-312383352960703697731036107387489022240438722286440535755432434024895943538526143152734018765152136237099843545283436302823662896262683524210047610980316838915921) (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G026082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-312383352960703697731036107387489022240438722286440535755432434024895943538526143152734018765152136237099843545283436302823662896262683524210047610980316838915921 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880) * (150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000 : Int) = (74727299063021646925317669984506708363754920977369684432976854085863243777693043688865777172363901265007257888033395704243074438053144916760711012271126045809115096882358451071 : Int) * 1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) / ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2))))) + ((q11EdgeS000G026082P07LogK : Rat) * L2.lo)) = N3.frac (74727299063021646925317669984506708363754920977369684432976854085863243777693043688865777172363901265007257888033395704243074438053144916760711012271126045809115096882358451071) (150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4106831449070098506099069346206987732357048935042787870238690177771872087423536079121589891506638573040881063418772763416037977155498471514396039799927774117888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-52473543873689274805483099777181806037702168786603324402787799651558999971186768188387051799602268978371126805626745792716139768637692808 : Int) * 4106831449070098506099069346206987732357048935042787870238690177771872087423536079121589891506638573040881063418772763416037977155498471514396039799927774117888 + (678294849725169702970350503316936801945677369766695878270657613767821419623026344524810060827976797265137784991780592609170549058585731658912871889 : Int) * 265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965) * (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 : Int) = (-312383352960181410696747726716201852352884680948942364180712078198627537175924920659624288479868032490262301411389280208379991839953622201434936597602953927561391 : Int) * 265595139114175365112457638495508093718909685318358972451674596108211032098292530259307064768346261326757453581752248462683328489020976965 * 4106831449070098506099069346206987732357048935042787870238690177771872087423536079121589891506638573040881063418772763416037977155498471514396039799927774117888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) / ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2))))) = N3.frac (-312383352960181410696747726716201852352884680948942364180712078198627537175924920659624288479868032490262301411389280208379991839953622201434936597602953927561391) (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902394436847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-312383352960181410696747726716201852352884680948942364180712078198627537175924920659624288479868032490262301411389280208379991839953622201434936597602953927561391 : Int) * 902394436847 + (1 : Int) * 1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880) * (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 : Int) = (-312383352958429261034326805981737547836496434566207997283734153383162924315940881860374000851214237813318735062483358417110312782768304560836249584038572226482351 : Int) * 1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 * 902394436847 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) / ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2))))) + ((q11EdgeS000G026082P07LogUp - q11EdgeS000G026082P07LogDown) / q11EdgeS000G026082P07LogDown)) = N3.frac (-312383352958429261034326805981737547836496434566207997283734153383162924315940881860374000851214237813318735062483358417110312782768304560836249584038572226482351) (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G026082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-312383352958429261034326805981737547836496434566207997283734153383162924315940881860374000851214237813318735062483358417110312782768304560836249584038572226482351 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880) * (150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000 : Int) = (74727299063238554111662811539686634504424784622782342051371299932585321390820480995346393614814993013649504190736312205892367319342684871641327452867383400923728865967572321409 : Int) * 1581130107891987924848141698289690276957463839991473330041895718442170753658061390461812108230055850620739209416227513915174621204866911533042475322972193035386880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) / ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2))))) + ((q11EdgeS000G026082P07LogUp - q11EdgeS000G026082P07LogDown) / q11EdgeS000G026082P07LogDown)) + ((q11EdgeS000G026082P07LogK : Rat) * L2.hi)) = N3.frac (74727299063238554111662811539686634504424784622782342051371299932585321390820480995346393614814993013649504190736312205892367319342684871641327452867383400923728865967572321409) (150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544893235799 : Int) * 150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000 ≤ (74727299063021646925317669984506708363754920977369684432976854085863243777693043688865777172363901265007257888033395704243074438053144916760711012271126045809115096882358451071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91566756270052955788617005355328900470542910685516182213257401135922156463699561168122209144532712752747781073567845526773080633607349203782752799347621839257883314985260548096 rfl
  have hInt115 : (74727299063021646925317669984506708363754920977369684432976854085863243777693043688865777172363901265007257888033395704243074438053144916760711012271126045809115096882358451071 : Int) * 1099511627776 < ((544893235799 : Int)+1) * 150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59221561209270233455476097890376730495401745685740963672390917959896435003019245142704293486660052542351401953339838219104626009007674555395644886940467248742116685014739451903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) / ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2))))) + ((q11EdgeS000G026082P07LogK : Rat) * L2.lo))) = N3.frac (544893235799) 1099511627776 := root129_rdn_cert (544893235799 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544893235802 : Int)-1) * 150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000 < (74727299063238554111662811539686634504424784622782342051371299932585321390820480995346393614814993013649504190736312205892367319342684871641327452867383400923728865967572321409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28482094846065328785451514351292970334290051178046483008834913230642352506153526977779319700105652328550766290777882621048877101353480035724089962252907955683972343412643856383 rfl
  have hInt119 : (74727299063238554111662811539686634504424784622782342051371299932585321390820480995346393614814993013649504190736312205892367319342684871641327452867383400923728865967572321409 : Int) * 1099511627776 ≤ (544893235802 : Int) * 150788317479323189244093103245705630965944656371257145885648319095818591466718806310826502631192765295099183026907683745877706642615023759178397686288089088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122306222633257860458641588894412660631654605193210662876813405865176238960565279333047182931087112966548416736129801124828829541261543723454307724035181132316027656587356143616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) / ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2))))) + ((q11EdgeS000G026082P07LogUp - q11EdgeS000G026082P07LogDown) / q11EdgeS000G026082P07LogDown)) + ((q11EdgeS000G026082P07LogK : Rat) * L2.hi))) = N3.frac (544893235802) 1099511627776 := root129_rup_cert (544893235802 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G026082P07LogPositive.lo = N3.frac (544893235799) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G026082P07LogPositive.hi = N3.frac (272446617901) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544893235799 : Int) * 1099511627776 = (544893235799 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) / ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2))))) + ((q11EdgeS000G026082P07LogK : Rat) * L2.lo))) = q11EdgeS000G026082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544893235802 : Int) * 549755813888 = (272446617901 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G026082P07LogY * q11EdgeS000G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082P07LogY) * q11EdgeS000G026082P07LogP6) / ((1 : Rat) - (q11EdgeS000G026082P07LogY ^ 2))))) + ((q11EdgeS000G026082P07LogUp - q11EdgeS000G026082P07LogDown) / q11EdgeS000G026082P07LogDown)) + ((q11EdgeS000G026082P07LogK : Rat) * L2.hi))) = q11EdgeS000G026082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G026082P07LogValue : QI := ⟨((544893235799 : Rat) / 1099511627776), ((272446617901 : Rat) / 549755813888)⟩
theorem q11EdgeS000G026082P07LogValue_exact : logI q11EdgeS000G026082P07LogArgument = q11EdgeS000G026082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082P07LogArgument q11EdgeS000G026082P07LogK q11EdgeS000G026082P07LogPositive q11EdgeS000G026082P07LogValue q11EdgeS000G026082P07LogK_exact q11EdgeS000G026082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P07LogArgument = N3.frac (1026751741377686937735916874961491772649) (625516643490995156097961196975062890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (625516643490995156097961196975062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625516643490995156097961196975062890624 rfl
  have hInt7 : (0 : Int) * 625516643490995156097961196975062890625 < (1026751741377686937735916874961491772649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1026751741377686937735916874961491772648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P07LogPositive.lo = N3.frac (544893235799) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G026082P07LogPositive.hi = N3.frac (272446617901) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G026082P07LogValue.lo = N3.frac (544893235799) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G026082P07LogValue.hi = N3.frac (272446617901) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544893235799 : Int) * 1099511627776 = (544893235799 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G026082P07LogPositive.lo = q11EdgeS000G026082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272446617901 : Int) * 549755813888 = (272446617901 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G026082P07LogPositive.hi = q11EdgeS000G026082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082P07AtanMagnitude : Rat := ((32021826246296917843 : Rat) / 1163780576250000000)
def q11EdgeS000G026082P07AtanReduced : Rat := ((1163780576250000000 : Rat) / 32021826246296917843)
def q11EdgeS000G026082P07AtanRatio : Rat := ((1163780576250000000 : Rat) / 32021826246296917843)
def q11EdgeS000G026082P07AtanDown : Rat := ((39959940633 : Rat) / 1099511627776)
def q11EdgeS000G026082P07AtanUp : Rat := ((19979970317 : Rat) / 549755813888)
def q11EdgeS000G026082P07AtanIndex : Nat := 0
theorem q11EdgeS000G026082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082P07AtanArgument = q11EdgeS000G026082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082P07AtanArgument = N3.frac (32021826246296917843) (1163780576250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1163780576250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1163780576249999999 rfl
  have hInt5 : (0 : Int) * 1163780576250000000 ≤ (32021826246296917843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32021826246296917843 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082P07AtanMagnitude = N3.frac (32021826246296917843) (1163780576250000000) := rfl
  have hInt8 : (1163780576250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1163780576250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32021826246296917843 : Int) * 1163780576250000000 = (32021826246296917843 : Int) * 1163780576250000000 := rfl
  have hBridge11 : q11EdgeS000G026082P07AtanArgument = q11EdgeS000G026082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082P07AtanMagnitude = q11EdgeS000G026082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G026082P07AtanMagnitude = N3.frac (32021826246296917843) (1163780576250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1163780576250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1163780576249999999 rfl
  have hInt5 : (1 : Int) * 1163780576250000000 < (32021826246296917843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30858045670046917842 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1163780576250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32021826246296917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32021826246296917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1163780576250000000 * (32021826246296917843 : Int) = (1163780576250000000 : Int) * 1 * (32021826246296917843 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082P07AtanMagnitude) = N3.frac (1163780576250000000) (32021826246296917843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082P07AtanReduced = N3.frac (1163780576250000000) (32021826246296917843) := rfl
  have hInt14 : (32021826246296917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32021826246296917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1163780576250000000 : Int) * 32021826246296917843 = (1163780576250000000 : Int) * 32021826246296917843 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082P07AtanMagnitude) = q11EdgeS000G026082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082P07AtanIndex_exact : atIdx q11EdgeS000G026082P07AtanReduced = q11EdgeS000G026082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G026082P07AtanReduced = N3.frac (1163780576250000000) (32021826246296917843) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (32021826246296917843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32021826246296917842 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1163780576250000000 : Int) * 8 < (1 : Int) * 32021826246296917843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22711581636296917842 rfl
  have hBridge13 : q11EdgeS000G026082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082P07AtanIndex]
theorem q11EdgeS000G026082P07AtanRatio_exact : (q11EdgeS000G026082P07AtanReduced - (q11EdgeS000G026082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082P07AtanReduced * ((q11EdgeS000G026082P07AtanIndex : Rat) / 4)) = q11EdgeS000G026082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G026082P07AtanReduced = N3.frac (1163780576250000000) (32021826246296917843) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32021826246296917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32021826246296917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1163780576250000000 : Int) * 1 - (0 : Int) * 32021826246296917843) * (32021826246296917843 : Int) = (1163780576250000000 : Int) * 32021826246296917843 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082P07AtanReduced - ((q11EdgeS000G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1163780576250000000) (32021826246296917843) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32021826246296917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1163780576250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 32021826246296917843 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082P07AtanReduced * ((q11EdgeS000G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082P07AtanReduced * ((q11EdgeS000G026082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32021826246296917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32021826246296917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1163780576250000000 : Int) * 1 * (32021826246296917843 : Int) = (1163780576250000000 : Int) * 32021826246296917843 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P07AtanReduced - ((q11EdgeS000G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P07AtanReduced * ((q11EdgeS000G026082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1163780576250000000) (32021826246296917843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082P07AtanRatio = N3.frac (1163780576250000000) (32021826246296917843) := rfl
  have hInt35 : (32021826246296917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32021826246296917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1163780576250000000 : Int) * 32021826246296917843 = (1163780576250000000 : Int) * 32021826246296917843 := rfl
  have hBridge38 : ((q11EdgeS000G026082P07AtanReduced - ((q11EdgeS000G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082P07AtanReduced * ((q11EdgeS000G026082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082P07AtanDown_exact : rdn q11EdgeS000G026082P07AtanRatio = q11EdgeS000G026082P07AtanDown := by
  have hBridge1 : q11EdgeS000G026082P07AtanRatio = N3.frac (1163780576250000000) (32021826246296917843) := rfl
  have hInt2 : 0 < (32021826246296917843 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39959940633 : Int) * 32021826246296917843 ≤ (1163780576250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4462712822841585381 rfl
  have hInt4 : (1163780576250000000 : Int) * 1099511627776 < ((39959940633 : Int)+1) * 32021826246296917843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27559113423455332461 rfl
  have hBridge5 : (rdn q11EdgeS000G026082P07AtanRatio) = N3.frac (39959940633) 1099511627776 := root129_rdn_cert (39959940633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39959940633 : Int) * 1099511627776 = (39959940633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082P07AtanRatio) = q11EdgeS000G026082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082P07AtanUp_exact : rup q11EdgeS000G026082P07AtanRatio = q11EdgeS000G026082P07AtanUp := by
  have hBridge1 : q11EdgeS000G026082P07AtanRatio = N3.frac (1163780576250000000) (32021826246296917843) := rfl
  have hInt2 : 0 < (32021826246296917843 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39959940634 : Int)-1) * 32021826246296917843 < (1163780576250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4462712822841585380 rfl
  have hInt4 : (1163780576250000000 : Int) * 1099511627776 ≤ (39959940634 : Int) * 32021826246296917843 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27559113423455332462 rfl
  have hBridge5 : (rup q11EdgeS000G026082P07AtanRatio) = N3.frac (39959940634) 1099511627776 := root129_rup_cert (39959940634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082P07AtanUp = N3.frac (19979970317) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39959940634 : Int) * 549755813888 = (19979970317 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082P07AtanRatio) = q11EdgeS000G026082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082P07AtanH0 : Rat := ((993728838326946856066611859240445288548287014568007747239645488567751045871103980623317256638985092868506849764137015161677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G026082P07AtanH1 : Rat := ((821703903729205537621408405880246186339365875126519187866934766074760734428867912683250172028864041 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G026082P07AtanH2 : Rat := ((135919001039666317597533983735599573279986367285608793225944182122768939757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G026082P07AtanH3 : Rat := ((16060020137968911547376996740934314312882336465191 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G026082P07AtanH4 : Rat := ((13283812844062384961801735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G026082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082P07AtanP1 : Rat := ((1596796855392884440689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G026082P07AtanP2 : Rat := ((2549760197392604303695616649925508358794721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G026082P07AtanP3 : Rat := ((4071449065202450861444293121889234374806561348461513294250802769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G026082P07AtanP4 : Rat := ((6501277064207572462622104813981408445973429944944211964758038724018756020187817467841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G026082P07AtanP5 : Rat := ((10381218772164535378634998068421597043209830394190472513853337851563186397350935631299614698639335529382449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G026082P07AtanP6 : Rat := ((16576697490537910966112609912703245029067170785896387160773030001166449319055909739432539570253053995663773284193924200938067361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G026082P07AtanH6_exact : hsum (-q11EdgeS000G026082P07AtanDown ^ 2) 6 0 = q11EdgeS000G026082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge8 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (-1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082P07AtanH5_exact : hsum (-q11EdgeS000G026082P07AtanDown ^ 2) 5 1 = q11EdgeS000G026082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge8 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (-1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1596796855392884440689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH6)) = q11EdgeS000G026082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P07AtanDown ^ 2) 5 0 q11EdgeS000G026082P07AtanH6 q11EdgeS000G026082P07AtanH5 q11EdgeS000G026082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f1613dd89d5cbfa7 : q11EdgeS000G026082P07AtanH4 = N3.frac (13283812844062384961801735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanH4_exact : hsum (-q11EdgeS000G026082P07AtanDown ^ 2) 4 2 = q11EdgeS000G026082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge8 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (-1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P07AtanH4 = N3.frac (13283812844062384961801735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1613dd89d5cbfa7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1596796855392884440689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1596796855392884440689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH5) = N3.frac (-1596796855392884440689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1596796855392884440689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283812844062384961801735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH5)) = N3.frac (13283812844062384961801735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283812844062384961801735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283812844062384961801735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH5)) = q11EdgeS000G026082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P07AtanDown ^ 2) 4 1 q11EdgeS000G026082P07AtanH5 q11EdgeS000G026082P07AtanH4 q11EdgeS000G026082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_828c1774896b22ad : q11EdgeS000G026082P07AtanH3 = N3.frac (16060020137968911547376996740934314312882336465191) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanH3_exact : hsum (-q11EdgeS000G026082P07AtanDown ^ 2) 3 3 = q11EdgeS000G026082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge8 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (-1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P07AtanH3 = N3.frac (16060020137968911547376996740934314312882336465191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_828c1774896b22ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P07AtanH4 = N3.frac (13283812844062384961801735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1613dd89d5cbfa7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1596796855392884440689 : Int) * (13283812844062384961801735 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2356838953002936123362345563542700476131643935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH4) = N3.frac (-2356838953002936123362345563542700476131643935) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2356838953002936123362345563542700476131643935 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16060020137968911547376996740934314312882336465191 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH4)) = N3.frac (16060020137968911547376996740934314312882336465191) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16060020137968911547376996740934314312882336465191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16060020137968911547376996740934314312882336465191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH4)) = q11EdgeS000G026082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P07AtanDown ^ 2) 3 2 q11EdgeS000G026082P07AtanH4 q11EdgeS000G026082P07AtanH3 q11EdgeS000G026082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_efbb8de61c8394b5 : q11EdgeS000G026082P07AtanH2 = N3.frac (135919001039666317597533983735599573279986367285608793225944182122768939757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanH2_exact : hsum (-q11EdgeS000G026082P07AtanDown ^ 2) 2 4 = q11EdgeS000G026082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge8 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (-1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P07AtanH2 = N3.frac (135919001039666317597533983735599573279986367285608793225944182122768939757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_efbb8de61c8394b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P07AtanH3 = N3.frac (16060020137968911547376996740934314312882336465191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_828c1774896b22ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1596796855392884440689 : Int) * (16060020137968911547376996740934314312882336465191 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-25644589653855156075984764321030487745978554762773309883899075352556599 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH3) = N3.frac (-25644589653855156075984764321030487745978554762773309883899075352556599) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-25644589653855156075984764321030487745978554762773309883899075352556599 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135919001039666317597533983735599573279986367285608793225944182122768939757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH3)) = N3.frac (135919001039666317597533983735599573279986367285608793225944182122768939757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135919001039666317597533983735599573279986367285608793225944182122768939757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135919001039666317597533983735599573279986367285608793225944182122768939757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH3)) = q11EdgeS000G026082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P07AtanDown ^ 2) 2 3 q11EdgeS000G026082P07AtanH3 q11EdgeS000G026082P07AtanH2 q11EdgeS000G026082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_83bc56b03bbf8fa7 : q11EdgeS000G026082P07AtanH1 = N3.frac (821703903729205537621408405880246186339365875126519187866934766074760734428867912683250172028864041) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanH1_exact : hsum (-q11EdgeS000G026082P07AtanDown ^ 2) 1 5 = q11EdgeS000G026082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge8 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (-1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P07AtanH1 = N3.frac (821703903729205537621408405880246186339365875126519187866934766074760734428867912683250172028864041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83bc56b03bbf8fa7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P07AtanH2 = N3.frac (135919001039666317597533983735599573279986367285608793225944182122768939757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_efbb8de61c8394b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1596796855392884440689 : Int) * (135919001039666317597533983735599573279986367285608793225944182122768939757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-217035033448281366891650331677125927558455326930709520892084312264619998892899691863410480572573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH2) = N3.frac (-217035033448281366891650331677125927558455326930709520892084312264619998892899691863410480572573) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-217035033448281366891650331677125927558455326930709520892084312264619998892899691863410480572573 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821703903729205537621408405880246186339365875126519187866934766074760734428867912683250172028864041 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH2)) = N3.frac (821703903729205537621408405880246186339365875126519187866934766074760734428867912683250172028864041) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821703903729205537621408405880246186339365875126519187866934766074760734428867912683250172028864041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821703903729205537621408405880246186339365875126519187866934766074760734428867912683250172028864041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH2)) = q11EdgeS000G026082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P07AtanDown ^ 2) 1 4 q11EdgeS000G026082P07AtanH2 q11EdgeS000G026082P07AtanH1 q11EdgeS000G026082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5a7e43de2f47dfaf : q11EdgeS000G026082P07AtanH0 = N3.frac (993728838326946856066611859240445288548287014568007747239645488567751045871103980623317256638985092868506849764137015161677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanH0_exact : hsum (-q11EdgeS000G026082P07AtanDown ^ 2) 0 6 = q11EdgeS000G026082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge8 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (-1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082P07AtanH0 = N3.frac (993728838326946856066611859240445288548287014568007747239645488567751045871103980623317256638985092868506849764137015161677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a7e43de2f47dfaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082P07AtanH1 = N3.frac (821703903729205537621408405880246186339365875126519187866934766074760734428867912683250172028864041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83bc56b03bbf8fa7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1596796855392884440689 : Int) * (821703903729205537621408405880246186339365875126519187866934766074760734428867912683250172028864041 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-437364736512950950917021980714283068649715671243305200158363700398288605379879309096204373867972234315871445370769788083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH1) = N3.frac (-437364736512950950917021980714283068649715671243305200158363700398288605379879309096204373867972234315871445370769788083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-437364736512950950917021980714283068649715671243305200158363700398288605379879309096204373867972234315871445370769788083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993728838326946856066611859240445288548287014568007747239645488567751045871103980623317256638985092868506849764137015161677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH1)) = N3.frac (993728838326946856066611859240445288548287014568007747239645488567751045871103980623317256638985092868506849764137015161677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993728838326946856066611859240445288548287014568007747239645488567751045871103980623317256638985092868506849764137015161677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993728838326946856066611859240445288548287014568007747239645488567751045871103980623317256638985092868506849764137015161677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082P07AtanDown ^ 2)) * q11EdgeS000G026082P07AtanH1)) = q11EdgeS000G026082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082P07AtanDown ^ 2) 0 5 q11EdgeS000G026082P07AtanH1 q11EdgeS000G026082P07AtanH0 q11EdgeS000G026082P07AtanH1_exact hBridge33
theorem q11EdgeS000G026082P07AtanP0_exact : (q11EdgeS000G026082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G026082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_875f4316175822c7 : q11EdgeS000G026082P07AtanP1 = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanP1_exact : (q11EdgeS000G026082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G026082P07AtanP1 = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_875f4316175822c7
  have hBridge2 : q11EdgeS000G026082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge10 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1596796855392884440689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P07AtanP0 * (q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1596796855392884440689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1596796855392884440689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P07AtanP0 * (q11EdgeS000G026082P07AtanDown ^ 2)) = q11EdgeS000G026082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07AtanDown ^ 2) 0 q11EdgeS000G026082P07AtanP0 q11EdgeS000G026082P07AtanP1 q11EdgeS000G026082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5daf3df0eb23ef06 : q11EdgeS000G026082P07AtanP2 = N3.frac (2549760197392604303695616649925508358794721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanP2_exact : (q11EdgeS000G026082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G026082P07AtanP2 = N3.frac (2549760197392604303695616649925508358794721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5daf3df0eb23ef06
  have hBridge2 : q11EdgeS000G026082P07AtanP1 = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_875f4316175822c7
  have hBridge3 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge10 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1596796855392884440689 : Int) * (1596796855392884440689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2549760197392604303695616649925508358794721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P07AtanP1 * (q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (2549760197392604303695616649925508358794721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2549760197392604303695616649925508358794721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2549760197392604303695616649925508358794721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P07AtanP1 * (q11EdgeS000G026082P07AtanDown ^ 2)) = q11EdgeS000G026082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07AtanDown ^ 2) 1 q11EdgeS000G026082P07AtanP1 q11EdgeS000G026082P07AtanP2 q11EdgeS000G026082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_afdcce9819950fe5 : q11EdgeS000G026082P07AtanP3 = N3.frac (4071449065202450861444293121889234374806561348461513294250802769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanP3_exact : (q11EdgeS000G026082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G026082P07AtanP3 = N3.frac (4071449065202450861444293121889234374806561348461513294250802769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_afdcce9819950fe5
  have hBridge2 : q11EdgeS000G026082P07AtanP2 = N3.frac (2549760197392604303695616649925508358794721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5daf3df0eb23ef06
  have hBridge3 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge10 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2549760197392604303695616649925508358794721 : Int) * (1596796855392884440689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4071449065202450861444293121889234374806561348461513294250802769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P07AtanP2 * (q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (4071449065202450861444293121889234374806561348461513294250802769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4071449065202450861444293121889234374806561348461513294250802769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4071449065202450861444293121889234374806561348461513294250802769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P07AtanP2 * (q11EdgeS000G026082P07AtanDown ^ 2)) = q11EdgeS000G026082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07AtanDown ^ 2) 2 q11EdgeS000G026082P07AtanP2 q11EdgeS000G026082P07AtanP3 q11EdgeS000G026082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fe19f148d73395cc : q11EdgeS000G026082P07AtanP4 = N3.frac (6501277064207572462622104813981408445973429944944211964758038724018756020187817467841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanP4_exact : (q11EdgeS000G026082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G026082P07AtanP4 = N3.frac (6501277064207572462622104813981408445973429944944211964758038724018756020187817467841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe19f148d73395cc
  have hBridge2 : q11EdgeS000G026082P07AtanP3 = N3.frac (4071449065202450861444293121889234374806561348461513294250802769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_afdcce9819950fe5
  have hBridge3 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge10 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4071449065202450861444293121889234374806561348461513294250802769 : Int) * (1596796855392884440689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6501277064207572462622104813981408445973429944944211964758038724018756020187817467841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P07AtanP3 * (q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (6501277064207572462622104813981408445973429944944211964758038724018756020187817467841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6501277064207572462622104813981408445973429944944211964758038724018756020187817467841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6501277064207572462622104813981408445973429944944211964758038724018756020187817467841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P07AtanP3 * (q11EdgeS000G026082P07AtanDown ^ 2)) = q11EdgeS000G026082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07AtanDown ^ 2) 3 q11EdgeS000G026082P07AtanP3 q11EdgeS000G026082P07AtanP4 q11EdgeS000G026082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_55fa61b658cda8db : q11EdgeS000G026082P07AtanP5 = N3.frac (10381218772164535378634998068421597043209830394190472513853337851563186397350935631299614698639335529382449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanP5_exact : (q11EdgeS000G026082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G026082P07AtanP5 = N3.frac (10381218772164535378634998068421597043209830394190472513853337851563186397350935631299614698639335529382449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_55fa61b658cda8db
  have hBridge2 : q11EdgeS000G026082P07AtanP4 = N3.frac (6501277064207572462622104813981408445973429944944211964758038724018756020187817467841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe19f148d73395cc
  have hBridge3 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge10 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6501277064207572462622104813981408445973429944944211964758038724018756020187817467841 : Int) * (1596796855392884440689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10381218772164535378634998068421597043209830394190472513853337851563186397350935631299614698639335529382449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P07AtanP4 * (q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (10381218772164535378634998068421597043209830394190472513853337851563186397350935631299614698639335529382449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10381218772164535378634998068421597043209830394190472513853337851563186397350935631299614698639335529382449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10381218772164535378634998068421597043209830394190472513853337851563186397350935631299614698639335529382449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P07AtanP4 * (q11EdgeS000G026082P07AtanDown ^ 2)) = q11EdgeS000G026082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07AtanDown ^ 2) 4 q11EdgeS000G026082P07AtanP4 q11EdgeS000G026082P07AtanP5 q11EdgeS000G026082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_031cab2d7f851ac3 : q11EdgeS000G026082P07AtanP6 = N3.frac (16576697490537910966112609912703245029067170785896387160773030001166449319055909739432539570253053995663773284193924200938067361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanP6_exact : (q11EdgeS000G026082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G026082P07AtanP6 = N3.frac (16576697490537910966112609912703245029067170785896387160773030001166449319055909739432539570253053995663773284193924200938067361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_031cab2d7f851ac3
  have hBridge2 : q11EdgeS000G026082P07AtanP5 = N3.frac (10381218772164535378634998068421597043209830394190472513853337851563186397350935631299614698639335529382449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_55fa61b658cda8db
  have hBridge3 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39959940633 : Int) * (39959940633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1596796855392884440689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082P07AtanDown ^ 2) = (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanDown) := pow_two q11EdgeS000G026082P07AtanDown
  have hBridge10 : (q11EdgeS000G026082P07AtanDown ^ 2) = N3.frac (1596796855392884440689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10381218772164535378634998068421597043209830394190472513853337851563186397350935631299614698639335529382449 : Int) * (1596796855392884440689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16576697490537910966112609912703245029067170785896387160773030001166449319055909739432539570253053995663773284193924200938067361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082P07AtanP5 * (q11EdgeS000G026082P07AtanDown ^ 2)) = N3.frac (16576697490537910966112609912703245029067170785896387160773030001166449319055909739432539570253053995663773284193924200938067361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16576697490537910966112609912703245029067170785896387160773030001166449319055909739432539570253053995663773284193924200938067361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16576697490537910966112609912703245029067170785896387160773030001166449319055909739432539570253053995663773284193924200938067361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082P07AtanP5 * (q11EdgeS000G026082P07AtanDown ^ 2)) = q11EdgeS000G026082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082P07AtanDown ^ 2) 5 q11EdgeS000G026082P07AtanP5 q11EdgeS000G026082P07AtanP6 q11EdgeS000G026082P07AtanP5_exact hBridge19
def q11EdgeS000G026082P07AtanSeries : QI := ⟨((624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303 : Rat) / (5005 * 2 ^ 520)), ((624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G026082P07AtanShifted : QI := ⟨((624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303 : Rat) / (5005 * 2 ^ 520)), ((624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G026082P07AtanPositive : QI := ⟨((502793920159531590063550743847208981695557178427179990826334549324998591722978526785040381044634469671429845728268447886545625764304693987232436913321308250548577694215874923 : Rat) / (95462799072265625 * 2 ^ 520)), ((502793920159829600929530477972394610573271993521652791728591780042902410038215609507058417836959316388703081157611626047379752838356576169689987351771110097273942999715763861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G026082P07AtanValue : QI := ⟨((1687166465169 : Rat) / 1099511627776), ((1687166465171 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ccff3b92b3acc7d3 : q11EdgeS000G026082P07AtanSeries.lo = N3.frac (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2a5e9cd64c3f69a : q11EdgeS000G026082P07AtanSeries.hi = N3.frac (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanSeries_exact : atser q11EdgeS000G026082P07AtanRatio = q11EdgeS000G026082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082P07AtanRatio q11EdgeS000G026082P07AtanDown q11EdgeS000G026082P07AtanUp q11EdgeS000G026082P07AtanH0 q11EdgeS000G026082P07AtanP6 q11EdgeS000G026082P07AtanSeries
    q11EdgeS000G026082P07AtanDown_exact q11EdgeS000G026082P07AtanUp_exact q11EdgeS000G026082P07AtanH0_exact q11EdgeS000G026082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P07AtanDown = N3.frac (39959940633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082P07AtanUp = N3.frac (19979970317) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G026082P07AtanH0 = N3.frac (993728838326946856066611859240445288548287014568007747239645488567751045871103980623317256638985092868506849764137015161677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a7e43de2f47dfaf
  have hBridge7 : q11EdgeS000G026082P07AtanP6 = N3.frac (16576697490537910966112609912703245029067170785896387160773030001166449319055909739432539570253053995663773284193924200938067361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_031cab2d7f851ac3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39959940633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39959940633 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (39959940633 : Int) * (993728838326946856066611859240445288548287014568007747239645488567751045871103980623317256638985092868506849764137015161677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (39709345384844851412567805788701946202874103855982395720780303347133611991332974835877739910818269424397525391928765178338433816721541 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanH0) = N3.frac (39709345384844851412567805788701946202874103855982395720780303347133611991332974835877739910818269424397525391928765178338433816721541) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39959940633 : Int) * (16576697490537910966112609912703245029067170785896387160773030001166449319055909739432539570253053995663773284193924200938067361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (662403847613095001441699566904308983907976503973691584633673705234139235540877428795530780335735370453667819865160648328787134655314979513 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanP6) = N3.frac (662403847613095001441699566904308983907976503973691584633673705234139235540877428795530780335735370453667819865160648328787134655314979513) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (662403847613095001441699566904308983907976503973691584633673705234139235540877428795530780335735370453667819865160648328787134655314979513 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (662403847613095001441699566904308983907976503973691584633673705234139235540877428795530780335735370453667819865160648328787134655314979513 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanP6) / (13 : Rat)) = N3.frac (662403847613095001441699566904308983907976503973691584633673705234139235540877428795530780335735370453667819865160648328787134655314979513) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((39709345384844851412567805788701946202874103855982395720780303347133611991332974835877739910818269424397525391928765178338433816721541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (662403847613095001441699566904308983907976503973691584633673705234139235540877428795530780335735370453667819865160648328787134655314979513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanH0) - ((q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanP6) / (13 : Rat))) = N3.frac (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((39709345384844851412567805788701946202874103855982395720780303347133611991332974835877739910818269424397525391928765178338433816721541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (662403847613095001441699566904308983907976503973691584633673705234139235540877428795530780335735370453667819865160648328787134655314979513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (624073487904541406985485388679371571204009164429553765886609934153981759320687007212705932486540717191921281963354050460392400036279277956801223475621971296313 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanH0) + ((q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanP6) / (13 : Rat))) = N3.frac (624073487904541406985485388679371571204009164429553765886609934153981759320687007212705932486540717191921281963354050460392400036279277956801223475621971296313) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19979970317 : Int) * 1099511627776 - (39959940633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G026082P07AtanUp - q11EdgeS000G026082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((624073487904541406985485388679371571204009164429553765886609934153981759320687007212705932486540717191921281963354050460392400036279277956801223475621971296313 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanH0) + ((q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P07AtanUp - q11EdgeS000G026082P07AtanDown)) = N3.frac (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082P07AtanSeries.lo = N3.frac (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccff3b92b3acc7d3
  have hBridge52 : q11EdgeS000G026082P07AtanSeries.hi = N3.frac (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2a5e9cd64c3f69a
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanH0) - ((q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanP6) / (13 : Rat))) = q11EdgeS000G026082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanH0) + ((q11EdgeS000G026082P07AtanDown * q11EdgeS000G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G026082P07AtanUp - q11EdgeS000G026082P07AtanDown)) = q11EdgeS000G026082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0226bb42c083bc4c : q11EdgeS000G026082P07AtanShifted.lo = N3.frac (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_380f448e700f42ae : q11EdgeS000G026082P07AtanShifted.hi = N3.frac (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanShifted_exact : atanS q11EdgeS000G026082P07AtanReduced = q11EdgeS000G026082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082P07AtanReduced q11EdgeS000G026082P07AtanRatio q11EdgeS000G026082P07AtanIndex q11EdgeS000G026082P07AtanSeries q11EdgeS000G026082P07AtanShifted
    q11EdgeS000G026082P07AtanIndex_exact q11EdgeS000G026082P07AtanRatio_exact q11EdgeS000G026082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P07AtanSeries.lo = N3.frac (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccff3b92b3acc7d3
  have hBridge5 : q11EdgeS000G026082P07AtanSeries.hi = N3.frac (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2a5e9cd64c3f69a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082P07AtanSeries.lo) = N3.frac (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082P07AtanSeries.hi) = N3.frac (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082P07AtanShifted.lo = N3.frac (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0226bb42c083bc4c
  have hBridge17 : q11EdgeS000G026082P07AtanShifted.hi = N3.frac (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_380f448e700f42ae
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082P07AtanSeries.lo) = q11EdgeS000G026082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082P07AtanSeries.hi) = q11EdgeS000G026082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8280b109adbd9563 : q11EdgeS000G026082P07AtanPositive.lo = N3.frac (502793920159531590063550743847208981695557178427179990826334549324998591722978526785040381044634469671429845728268447886545625764304693987232436913321308250548577694215874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ace3b445e953ea6f : q11EdgeS000G026082P07AtanPositive.hi = N3.frac (502793920159829600929530477972394610573271993521652791728591780042902410038215609507058417836959316388703081157611626047379752838356576169689987351771110097273942999715763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082P07AtanPositive_exact : atanP q11EdgeS000G026082P07AtanMagnitude = q11EdgeS000G026082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082P07AtanMagnitude q11EdgeS000G026082P07AtanReduced q11EdgeS000G026082P07AtanShifted q11EdgeS000G026082P07AtanPositive
    q11EdgeS000G026082P07AtanReduced_exact q11EdgeS000G026082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P07AtanMagnitude = N3.frac (32021826246296917843) (1163780576250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1163780576250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1163780576249999999 rfl
  have hInt7 : (1 : Int) * 1163780576250000000 < (32021826246296917843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30858045670046917842 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082P07AtanShifted.lo = N3.frac (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0226bb42c083bc4c
  have hBridge24 : q11EdgeS000G026082P07AtanShifted.hi = N3.frac (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_380f448e700f42ae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (624073487920165758479816929797436465339123961789825499590648114764031839903611992765498859415242849237754059279008984250655040183870995075076061343579953627193 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502793920159531590063550743847208981695557178427179990826334549324998591722978526785040381044634469671429845728268447886545625764304693987232436913321308250548577694215874923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P07AtanShifted.hi) = N3.frac (502793920159531590063550743847208981695557178427179990826334549324998591722978526785040381044634469671429845728268447886545625764304693987232436913321308250548577694215874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (624073487904541406475434426017288420093900497913235848277468026094239239152758254182418721120065097019362581104837815211068178740105578743635129791029437071303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502793920159829600929530477972394610573271993521652791728591780042902410038215609507058417836959316388703081157611626047379752838356576169689987351771110097273942999715763861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P07AtanShifted.lo) = N3.frac (502793920159829600929530477972394610573271993521652791728591780042902410038215609507058417836959316388703081157611626047379752838356576169689987351771110097273942999715763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082P07AtanPositive.lo = N3.frac (502793920159531590063550743847208981695557178427179990826334549324998591722978526785040381044634469671429845728268447886545625764304693987232436913321308250548577694215874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8280b109adbd9563
  have hBridge46 : q11EdgeS000G026082P07AtanPositive.hi = N3.frac (502793920159829600929530477972394610573271993521652791728591780042902410038215609507058417836959316388703081157611626047379752838356576169689987351771110097273942999715763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ace3b445e953ea6f
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (502793920159531590063550743847208981695557178427179990826334549324998591722978526785040381044634469671429845728268447886545625764304693987232436913321308250548577694215874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502793920159531590063550743847208981695557178427179990826334549324998591722978526785040381044634469671429845728268447886545625764304693987232436913321308250548577694215874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082P07AtanShifted.hi) = q11EdgeS000G026082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (502793920159829600929530477972394610573271993521652791728591780042902410038215609507058417836959316388703081157611626047379752838356576169689987351771110097273942999715763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502793920159829600929530477972394610573271993521652791728591780042902410038215609507058417836959316388703081157611626047379752838356576169689987351771110097273942999715763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082P07AtanShifted.lo) = q11EdgeS000G026082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082P07AtanValue_exact : atanI q11EdgeS000G026082P07AtanArgument = q11EdgeS000G026082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082P07AtanArgument q11EdgeS000G026082P07AtanMagnitude q11EdgeS000G026082P07AtanPositive q11EdgeS000G026082P07AtanValue
    q11EdgeS000G026082P07AtanMagnitude_exact q11EdgeS000G026082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P07AtanArgument = N3.frac (32021826246296917843) (1163780576250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1163780576250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1163780576249999999 rfl
  have hInt7 : (0 : Int) * 1163780576250000000 ≤ (32021826246296917843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32021826246296917843 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082P07AtanPositive.lo = N3.frac (502793920159531590063550743847208981695557178427179990826334549324998591722978526785040381044634469671429845728268447886545625764304693987232436913321308250548577694215874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8280b109adbd9563
  have hBridge10 : q11EdgeS000G026082P07AtanPositive.hi = N3.frac (502793920159829600929530477972394610573271993521652791728591780042902410038215609507058417836959316388703081157611626047379752838356576169689987351771110097273942999715763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ace3b445e953ea6f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1687166465169 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (502793920159531590063550743847208981695557178427179990826334549324998591722978526785040381044634469671429845728268447886545625764304693987232436913321308250548577694215874923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 224828544288842559472913490423527234832861016380688123682311360839116356506611970869642825102743078616946245534303868081041949297131043589377289358226651128901416527748661248 rfl
  have hInt13 : (502793920159531590063550743847208981695557178427179990826334549324998591722978526785040381044634469671429845728268447886545625764304693987232436913321308250548577694215874923 : Int) * 1099511627776 < ((1687166465169 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102837855561561241715406798228915440304024852428222661744966105107306636513495952074172511139079927513857511546864895026980698083112084255260896253469886471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G026082P07AtanPositive.lo) = N3.frac (1687166465169) 1099511627776 := root129_rdn_cert (1687166465169 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1687166465171 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (502793920159829600929530477972394610573271993521652791728591780042902410038215609507058417836959316388703081157611626047379752838356576169689987351771110097273942999715763861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 224828556786751607295139367269532955330619688170586557563450237284780090530120597086777366339705215561334542593040094095836372227360630346303230304187375807319828135344603135 rfl
  have hInt17 : (502793920159829600929530477972394610573271993521652791728591780042902410038215609507058417836959316388703081157611626047379752838356576169689987351771110097273942999715763861 : Int) * 1099511627776 ≤ (1687166465171 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102837843063652193893180921382909719806266180638324227863827228661642902489987325857037969902117790569469214488128669012186275152882497498334955307509161792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G026082P07AtanPositive.hi) = N3.frac (1687166465171) 1099511627776 := root129_rup_cert (1687166465171 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082P07AtanValue.lo = N3.frac (1687166465169) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G026082P07AtanValue.hi = N3.frac (1687166465171) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687166465169 : Int) * 1099511627776 = (1687166465169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082P07AtanPositive.lo) = q11EdgeS000G026082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687166465171 : Int) * 1099511627776 = (1687166465171 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082P07AtanPositive.hi) = q11EdgeS000G026082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082P07 : EV := ⟨⟨((-245105120151 : Rat) / 274877906944), ((-980420480601 : Rat) / 1099511627776)⟩, ⟨((544893235799 : Rat) / 2199023255552), ((272446617901 : Rat) / 1099511627776)⟩, ⟨((1687166465169 : Rat) / 1099511627776), ((1687166465171 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G026082P07AtU_exact : edge q11EdgeS000G026082P07U q11EdgeS000G026082Y = q11EdgeS000G026082P07 := by
  refine q11Edge082_exact q11EdgeS000G026082P07U q11EdgeS000G026082Y q11EdgeS000G026082P07LogArgument q11EdgeS000G026082P07AtanArgument q11EdgeS000G026082P07LogValue q11EdgeS000G026082P07AtanValue q11EdgeS000G026082P07
    q11EdgeS000G026082P07LogArgument_exact q11EdgeS000G026082P07AtanArgument_exact q11EdgeS000G026082P07LogValue_exact q11EdgeS000G026082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082P07U = N3.frac (32021826246296917843) (25010330735338050625) := rfl
  have hBridge5 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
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
  have hInt17 : 0 < (25010330735338050625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25010330735338050624 rfl
  have hInt18 : (0 : Int) * 25010330735338050625 ≤ (32021826246296917843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32021826246296917843 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082P07LogValue.lo = N3.frac (544893235799) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G026082P07LogValue.hi = N3.frac (272446617901) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544893235799 : Int) * (2199023255552 : Int) = (544893235799 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.lo) = N3.frac (544893235799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272446617901 : Int) * (1099511627776 : Int) = (272446617901 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.hi) = N3.frac (272446617901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082P07AtanValue.lo = N3.frac (1687166465169) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G026082P07AtanValue.hi = N3.frac (1687166465171) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544893235799 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654130019753 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654130019753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25010330735338050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (54998298916055326176648888320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32021826246296917843 : Int) * (-1654130019753 : Int) * (54998298916055326176648888320000 : Int) = (-52968264081314254554744608152779 : Int) * 25010330735338050625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.lo) - (1 : Rat))) = N3.frac (-52968264081314254554744608152779) (54998298916055326176648888320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (1687166465169 : Int) * (343739368225345788604055552 : Int) = (24543644513300679670453125 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082P07AtanValue.lo) = N3.frac (24543644513300679670453125) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (54998298916055326176648888320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (54998298916055326176648888320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-52968264081314254554744608152779 : Int) * 343739368225345788604055552 + (24543644513300679670453125 : Int) * 54998298916055326176648888320000) * (54998298916055326176648888320000 : Int) = (-49041280959186145807472108152779 : Int) * 54998298916055326176648888320000 * 343739368225345788604055552 := rfl
  have hBridge57 : ((q11EdgeS000G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P07AtanValue.lo)) = N3.frac (-49041280959186145807472108152779) (54998298916055326176648888320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272446617901 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827065009875 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827065009875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25010330735338050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (219993195664221304706595553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32021826246296917843 : Int) * (-827065009875 : Int) * (219993195664221304706595553280 : Int) = (-211873056324872756304022869597 : Int) * 25010330735338050625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.hi) - (1 : Rat))) = N3.frac (-211873056324872756304022869597) (219993195664221304706595553280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (1687166465171 : Int) * (343739368225345788604055552 : Int) = (24543644513329774184859375 : Int) * 40016529176540881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082P07AtanValue.hi) = N3.frac (24543644513329774184859375) (343739368225345788604055552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (219993195664221304706595553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343739368225345788604055552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (219993195664221304706595553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-211873056324872756304022869597 : Int) * 343739368225345788604055552 + (24543644513329774184859375 : Int) * 219993195664221304706595553280) * (219993195664221304706595553280 : Int) = (-196165123836341700825712869597 : Int) * 219993195664221304706595553280 * 343739368225345788604055552 := rfl
  have hBridge77 : ((q11EdgeS000G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P07AtanValue.hi)) = N3.frac (-196165123836341700825712869597) (219993195664221304706595553280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (54998298916055326176648888320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-980420480604 : Int) * 54998298916055326176648888320000 ≤ (-49041280959186145807472108152779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26501345002749350076363357290496 rfl
  have hInt80 : (-49041280959186145807472108152779 : Int) * 1099511627776 < ((-980420480604 : Int)+1) * 54998298916055326176648888320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28496953913305976100285531029503 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P07AtanValue.lo))) = N3.frac (-980420480604) 1099511627776 := root129_rdn_cert (-980420480604 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (219993195664221304706595553280 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-980420480601 : Int)-1) * 219993195664221304706595553280 < (-196165123836341700825712869597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108992876699936419824206348287 rfl
  have hInt84 : (-196165123836341700825712869597 : Int) * 1099511627776 ≤ (-980420480601 : Int) * 219993195664221304706595553280 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111000318964284884882389204992 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P07AtanValue.hi))) = N3.frac (-980420480601) 1099511627776 := root129_rup_cert (-980420480601 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082P07.g.lo = N3.frac (-245105120151) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-980420480604 : Int) * 274877906944 = (-245105120151 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P07AtanValue.lo))) = q11EdgeS000G026082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082P07.g.hi = N3.frac (-980420480601) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-980420480601 : Int) * 1099511627776 = (-980420480601 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082P07AtanValue.hi))) = q11EdgeS000G026082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082P07.l.lo = N3.frac (544893235799) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544893235799 : Int) * 2199023255552 = (544893235799 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.lo) = q11EdgeS000G026082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082P07.l.hi = N3.frac (272446617901) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272446617901 : Int) * 1099511627776 = (272446617901 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082P07LogValue.hi) = q11EdgeS000G026082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082P07.a.lo = N3.frac (1687166465169) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687166465169 : Int) * 1099511627776 = (1687166465169 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G026082P07AtanValue.lo = q11EdgeS000G026082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082P07.a.hi = N3.frac (1687166465171) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687166465171 : Int) * 1099511627776 = (1687166465171 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G026082P07AtanValue.hi = q11EdgeS000G026082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082P07_exact : edge (q11EdgeS000G026082X - pinnedEdge 7) q11EdgeS000G026082Y = q11EdgeS000G026082P07 := by
  rw [q11EdgeS000G026082P07U_exact]
  exact q11EdgeS000G026082P07AtU_exact

end Li2Lean.P0.Q11Data
end
