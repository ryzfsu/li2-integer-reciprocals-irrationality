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
def q11EdgeS004G023082P02U : Rat := ((561490173199404221501 : Rat) / 365191213166096245000)
def q11EdgeS004G023082P02LogArgument : Rat := ((401620586775848612696221912898419870693001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082P02AtanArgument : Rat := ((561490173199404221501 : Rat) / 293852636837500000000)
theorem q11EdgeS004G023082P02U_exact : q11EdgeS004G023082X - pinnedEdge 2 = q11EdgeS004G023082P02U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 32 - (16 : Int) * 365191213166096245000) * (365191213166096245000 : Int) = (561490173199404221501 : Int) * 365191213166096245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G023082X - pinnedEdge 2) = N3.frac (561490173199404221501) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082P02U = N3.frac (561490173199404221501) (365191213166096245000) := rfl
  have hInt9 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (561490173199404221501 : Int) * 365191213166096245000 = (561490173199404221501 : Int) * 365191213166096245000 := rfl
  have hBridge12 : (q11EdgeS004G023082X - pinnedEdge 2) = q11EdgeS004G023082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082P02LogArgument_exact : q11EdgeS004G023082P02U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082P02LogArgument := by
  have hBridge1 : q11EdgeS004G023082P02U = N3.frac (561490173199404221501) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (561490173199404221501 : Int) * (561490173199404221501 : Int) * (133364622173725147400178332603100025000000 : Int) = (315271214599496950694815662898419870693001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082P02U * q11EdgeS004G023082P02U) = N3.frac (315271214599496950694815662898419870693001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02U ^ 2) = (q11EdgeS004G023082P02U * q11EdgeS004G023082P02U) := pow_two q11EdgeS004G023082P02U
  have hBridge8 : (q11EdgeS004G023082P02U ^ 2) = N3.frac (315271214599496950694815662898419870693001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((315271214599496950694815662898419870693001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (401620586775848612696221912898419870693001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082P02U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (401620586775848612696221912898419870693001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082P02LogArgument = N3.frac (401620586775848612696221912898419870693001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (401620586775848612696221912898419870693001 : Int) * 133364622173725147400178332603100025000000 = (401620586775848612696221912898419870693001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082P02U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082P02AtanArgument_exact : q11EdgeS004G023082P02U / q11EdgeS004G023082Y = q11EdgeS004G023082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G023082P02U = N3.frac (561490173199404221501) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (561490173199404221501 : Int) * 73038242633219249 * (293852636837500000000 : Int) = (561490173199404221501 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082P02U / q11EdgeS004G023082Y) = N3.frac (561490173199404221501) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082P02AtanArgument = N3.frac (561490173199404221501) (293852636837500000000) := rfl
  have hInt10 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (561490173199404221501 : Int) * 293852636837500000000 = (561490173199404221501 : Int) * 293852636837500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082P02U / q11EdgeS004G023082Y) = q11EdgeS004G023082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082P02LogK : Int := 2
def q11EdgeS004G023082P02LogDown : Rat := ((51736277807 : Rat) / 68719476736)
def q11EdgeS004G023082P02LogUp : Rat := ((827780444913 : Rat) / 1099511627776)
def q11EdgeS004G023082P02LogY : Rat := ((-16983198929 : Rat) / 120455754543)
theorem q11EdgeS004G023082P02LogK_exact : logRed q11EdgeS004G023082P02LogArgument = q11EdgeS004G023082P02LogK := by
  have hBridge1 : q11EdgeS004G023082P02LogArgument = N3.frac (401620586775848612696221912898419870693001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2358480429538613964634714568421471692999 : Int) * 401620586775848612696221912898419870693001 + (7102440501625544264559204676453845135794 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082P02LogArgument.num = (401620586775848612696221912898419870693001 : Int) ∧ q11EdgeS004G023082P02LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (-2358480429538613964634714568421471692999) (7102440501625544264559204676453845135794) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 401620586775848612696221912898419870693001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (401620586775848612696221912898419870693001 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 401620586775848612696221912898419870693001 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 133364622173725147400178332603100025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (133364622173725147400178332603100025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 133364622173725147400178332603100025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (533458488694900589600713330412400100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (401620586775848612696221912898419870693001 : Int) * 1 * (533458488694900589600713330412400100000000 : Int) = (401620586775848612696221912898419870693001 : Int) * 133364622173725147400178332603100025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082P02LogArgument / pow2z (2 : Int)) = N3.frac (401620586775848612696221912898419870693001) (533458488694900589600713330412400100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (533458488694900589600713330412400100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533458488694900589600713330412400099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (401620586775848612696221912898419870693001 : Int) * 3 ≤ (4 : Int) * 533458488694900589600713330412400100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928972194452056520314187582954340787920997 rfl
  have hBridge42 : (q11EdgeS004G023082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (533458488694900589600713330412400100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533458488694900589600713330412400099999999 rfl
  have hInt45 : (2 : Int) * 533458488694900589600713330412400100000000 ≤ (401620586775848612696221912898419870693001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137944782937744658887239077870459412079003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G023082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 401620586775848612696221912898419870693001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G023082P02LogDown_exact : rdn (q11EdgeS004G023082P02LogArgument / pow2z q11EdgeS004G023082P02LogK) = q11EdgeS004G023082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P02LogArgument = N3.frac (401620586775848612696221912898419870693001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (533458488694900589600713330412400100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (401620586775848612696221912898419870693001 : Int) * 1 * (533458488694900589600713330412400100000000 : Int) = (401620586775848612696221912898419870693001 : Int) * 133364622173725147400178332603100025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P02LogArgument / pow2z q11EdgeS004G023082P02LogK) = N3.frac (401620586775848612696221912898419870693001) (533458488694900589600713330412400100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (533458488694900589600713330412400100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827780444912 : Int) * 533458488694900589600713330412400100000000 ≤ (401620586775848612696221912898419870693001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317635504084734574916306944211675480395776 rfl
  have hInt18 : (401620586775848612696221912898419870693001 : Int) * 1099511627776 < ((827780444912 : Int)+1) * 533458488694900589600713330412400100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215822984610166014684406386200724619604223 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082P02LogArgument / pow2z q11EdgeS004G023082P02LogK)) = N3.frac (827780444912) 1099511627776 := root129_rdn_cert (827780444912 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P02LogDown = N3.frac (51736277807) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827780444912 : Int) * 68719476736 = (51736277807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082P02LogArgument / pow2z q11EdgeS004G023082P02LogK)) = q11EdgeS004G023082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P02LogUp_exact : rup (q11EdgeS004G023082P02LogArgument / pow2z q11EdgeS004G023082P02LogK) = q11EdgeS004G023082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G023082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P02LogArgument = N3.frac (401620586775848612696221912898419870693001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (533458488694900589600713330412400100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (401620586775848612696221912898419870693001 : Int) * 1 * (533458488694900589600713330412400100000000 : Int) = (401620586775848612696221912898419870693001 : Int) * 133364622173725147400178332603100025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P02LogArgument / pow2z q11EdgeS004G023082P02LogK) = N3.frac (401620586775848612696221912898419870693001) (533458488694900589600713330412400100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (533458488694900589600713330412400100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827780444913 : Int)-1) * 533458488694900589600713330412400100000000 < (401620586775848612696221912898419870693001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317635504084734574916306944211675480395775 rfl
  have hInt18 : (401620586775848612696221912898419870693001 : Int) * 1099511627776 ≤ (827780444913 : Int) * 533458488694900589600713330412400100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215822984610166014684406386200724619604224 rfl
  have hBridge19 : (rup (q11EdgeS004G023082P02LogArgument / pow2z q11EdgeS004G023082P02LogK)) = N3.frac (827780444913) 1099511627776 := root129_rup_cert (827780444913 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P02LogUp = N3.frac (827780444913) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827780444913 : Int) * 1099511627776 = (827780444913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082P02LogArgument / pow2z q11EdgeS004G023082P02LogK)) = q11EdgeS004G023082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P02LogY_exact : logCoordinate q11EdgeS004G023082P02LogDown = q11EdgeS004G023082P02LogY := by
  have hBridge1 : q11EdgeS004G023082P02LogDown = N3.frac (51736277807) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((51736277807 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-16983198929 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082P02LogDown - (1 : Rat)) = N3.frac (-16983198929) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((51736277807 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (120455754543 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082P02LogDown + (1 : Rat)) = N3.frac (120455754543) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-16983198929 : Int) * 68719476736 * (120455754543 : Int) = (-16983198929 : Int) * 68719476736 * (120455754543 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082P02LogDown - (1 : Rat)) / (q11EdgeS004G023082P02LogDown + (1 : Rat))) = N3.frac (-16983198929) (120455754543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082P02LogDown = ((q11EdgeS004G023082P02LogDown - (1 : Rat)) / (q11EdgeS004G023082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082P02LogDown = N3.frac (-16983198929) (120455754543) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt23 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-16983198929 : Int) * 120455754543 = (-16983198929 : Int) * 120455754543 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082P02LogDown = q11EdgeS004G023082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082P02LogH0 : Rat := ((249252233221148297721078856548558494992668360829573293446916271746771615367257734718251115423248903147521896427148 : Rat) / 247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865)
def q11EdgeS004G023082P02LogH1 : Rat := ((5756823860984025139342522370284471593576438872253570205239180305111239276315296422188714763 : Rat) / 17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385)
def q11EdgeS004G023082P02LogH2 : Rat := ((238602349379191875170300456922267196270053362344861419585906519038048 : Rat) / 1176050698009356841654079531888173335534483103610101229484857331008865)
def q11EdgeS004G023082P02LogH3 : Rat := ((2352197066132984874881635195635830366648280055 : Rat) / 16210668875810202873928746350482737619376449677)
def q11EdgeS004G023082P02LogH4 : Rat := ((18022370915612888583412 : Rat) / 159605476827758116527339)
def q11EdgeS004G023082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P02LogP1 : Rat := ((288429045861986747041 : Rat) / 14509588802523465138849)
def q11EdgeS004G023082P02LogP2 : Rat := ((83191314496856054246405563764324922255681 : Rat) / 210528167218314323038035666889386202849044801)
def q11EdgeS004G023082P02LogP3 : Rat := ((23994791464332657793968687260716608971919459155184689272189921 : Rat) / 3054677137686641147153453329579671001388267801584678518142486574049)
def q11EdgeS004G023082P02LogP4 : Rat := ((6920794807714812290093455894237061462687328255311676636425200287958804829136773761 : Rat) / 44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601)
def q11EdgeS004G023082P02LogP5 : Rat := ((1996158242995775344426252581094002317444421571005694550480410806405521923343814486748097675313953191201 : Rat) / 643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249)
def q11EdgeS004G023082P02LogP6 : Rat := ((575750017416811372086416516741344976547330468951804567059818628554694645883459067672863378918087311651615552726491093986241 : Rat) / 9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401)
theorem q11EdgeS004G023082P02LogH6_exact : hsum (q11EdgeS004G023082P02LogY ^ 2) 6 0 = q11EdgeS004G023082P02LogH6 := by
  have hBridge1 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt2 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge6 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge8 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082P02LogH5_exact : hsum (q11EdgeS004G023082P02LogY ^ 2) 5 1 = q11EdgeS004G023082P02LogH5 := by
  have hBridge1 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt2 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge6 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge8 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288429045861986747041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14509588802523465138849 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH6)) = q11EdgeS004G023082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 5 0 q11EdgeS004G023082P02LogH6 q11EdgeS004G023082P02LogH5 q11EdgeS004G023082P02LogH6_exact hBridge32
theorem q11EdgeS004G023082P02LogH4_exact : hsum (q11EdgeS004G023082P02LogY ^ 2) 4 2 = q11EdgeS004G023082P02LogH4 := by
  have hBridge1 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt2 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge6 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge8 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P02LogH4 = N3.frac (18022370915612888583412) (159605476827758116527339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159605476827758116527339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288429045861986747041 : Int) * (1 : Int) * (159605476827758116527339 : Int) = (288429045861986747041 : Int) * 14509588802523465138849 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH5) = N3.frac (288429045861986747041) (159605476827758116527339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159605476827758116527339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159605476827758116527339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159605476827758116527339 + (288429045861986747041 : Int) * 9) * (159605476827758116527339 : Int) = (18022370915612888583412 : Int) * 9 * 159605476827758116527339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH5)) = N3.frac (18022370915612888583412) (159605476827758116527339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159605476827758116527339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159605476827758116527339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18022370915612888583412 : Int) * 159605476827758116527339 = (18022370915612888583412 : Int) * 159605476827758116527339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH5)) = q11EdgeS004G023082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 4 1 q11EdgeS004G023082P02LogH5 q11EdgeS004G023082P02LogH4 q11EdgeS004G023082P02LogH5_exact hBridge32
theorem q11EdgeS004G023082P02LogH3_exact : hsum (q11EdgeS004G023082P02LogY ^ 2) 3 3 = q11EdgeS004G023082P02LogH3 := by
  have hBridge1 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt2 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge6 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge8 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P02LogH3 = N3.frac (2352197066132984874881635195635830366648280055) (16210668875810202873928746350482737619376449677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P02LogH4 = N3.frac (18022370915612888583412) (159605476827758116527339) := rfl
  have hInt19 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159605476827758116527339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2315809839401457553418392335783248231339492811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288429045861986747041 : Int) * (18022370915612888583412 : Int) * (2315809839401457553418392335783248231339492811 : Int) = (5198175247361045923320408550368876472683892 : Int) * 14509588802523465138849 * 159605476827758116527339 := rfl
  have hBridge23 : ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH4) = N3.frac (5198175247361045923320408550368876472683892) (2315809839401457553418392335783248231339492811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2315809839401457553418392335783248231339492811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16210668875810202873928746350482737619376449677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2315809839401457553418392335783248231339492811 + (5198175247361045923320408550368876472683892 : Int) * 7) * (16210668875810202873928746350482737619376449677 : Int) = (2352197066132984874881635195635830366648280055 : Int) * 7 * 2315809839401457553418392335783248231339492811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH4)) = N3.frac (2352197066132984874881635195635830366648280055) (16210668875810202873928746350482737619376449677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16210668875810202873928746350482737619376449677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16210668875810202873928746350482737619376449677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2352197066132984874881635195635830366648280055 : Int) * 16210668875810202873928746350482737619376449677 = (2352197066132984874881635195635830366648280055 : Int) * 16210668875810202873928746350482737619376449677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH4)) = q11EdgeS004G023082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 3 2 q11EdgeS004G023082P02LogH4 q11EdgeS004G023082P02LogH3 q11EdgeS004G023082P02LogH4_exact hBridge32
theorem q11EdgeS004G023082P02LogH2_exact : hsum (q11EdgeS004G023082P02LogY ^ 2) 2 4 = q11EdgeS004G023082P02LogH2 := by
  have hBridge1 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt2 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge6 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge8 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P02LogH2 = N3.frac (238602349379191875170300456922267196270053362344861419585906519038048) (1176050698009356841654079531888173335534483103610101229484857331008865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P02LogH3 = N3.frac (2352197066132984874881635195635830366648280055) (16210668875810202873928746350482737619376449677) := rfl
  have hInt19 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16210668875810202873928746350482737619376449677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (235210139601871368330815906377634667106896620722020245896971466201773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288429045861986747041 : Int) * (2352197066132984874881635195635830366648280055 : Int) * (235210139601871368330815906377634667106896620722020245896971466201773 : Int) = (678441955464101367896910108926505832631348324568234737787010567255 : Int) * 14509588802523465138849 * 16210668875810202873928746350482737619376449677 := rfl
  have hBridge23 : ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH3) = N3.frac (678441955464101367896910108926505832631348324568234737787010567255) (235210139601871368330815906377634667106896620722020245896971466201773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235210139601871368330815906377634667106896620722020245896971466201773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1176050698009356841654079531888173335534483103610101229484857331008865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 235210139601871368330815906377634667106896620722020245896971466201773 + (678441955464101367896910108926505832631348324568234737787010567255 : Int) * 5) * (1176050698009356841654079531888173335534483103610101229484857331008865 : Int) = (238602349379191875170300456922267196270053362344861419585906519038048 : Int) * 5 * 235210139601871368330815906377634667106896620722020245896971466201773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH3)) = N3.frac (238602349379191875170300456922267196270053362344861419585906519038048) (1176050698009356841654079531888173335534483103610101229484857331008865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1176050698009356841654079531888173335534483103610101229484857331008865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1176050698009356841654079531888173335534483103610101229484857331008865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238602349379191875170300456922267196270053362344861419585906519038048 : Int) * 1176050698009356841654079531888173335534483103610101229484857331008865 = (238602349379191875170300456922267196270053362344861419585906519038048 : Int) * 1176050698009356841654079531888173335534483103610101229484857331008865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH3)) = q11EdgeS004G023082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 2 3 q11EdgeS004G023082P02LogH3 q11EdgeS004G023082P02LogH2 q11EdgeS004G023082P02LogH3_exact hBridge32
theorem q11EdgeS004G023082P02LogH1_exact : hsum (q11EdgeS004G023082P02LogY ^ 2) 1 5 = q11EdgeS004G023082P02LogH1 := by
  have hBridge1 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt2 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge6 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge8 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P02LogH1 = N3.frac (5756823860984025139342522370284471593576438872253570205239180305111239276315296422188714763) (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P02LogH2 = N3.frac (238602349379191875170300456922267196270053362344861419585906519038048) (1176050698009356841654079531888173335534483103610101229484857331008865) := rfl
  have hInt19 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1176050698009356841654079531888173335534483103610101229484857331008865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288429045861986747041 : Int) * (238602349379191875170300456922267196270053362344861419585906519038048 : Int) * (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 : Int) = (68819847971868718404838743444577395412020104511614126279638887836215468898882732030415968 : Int) * 14509588802523465138849 * 1176050698009356841654079531888173335534483103610101229484857331008865 := rfl
  have hBridge23 : ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH2) = N3.frac (68819847971868718404838743444577395412020104511614126279638887836215468898882732030415968) (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 + (68819847971868718404838743444577395412020104511614126279638887836215468898882732030415968 : Int) * 3) * (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 : Int) = (5756823860984025139342522370284471593576438872253570205239180305111239276315296422188714763 : Int) * 3 * 17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH2)) = N3.frac (5756823860984025139342522370284471593576438872253570205239180305111239276315296422188714763) (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5756823860984025139342522370284471593576438872253570205239180305111239276315296422188714763 : Int) * 17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 = (5756823860984025139342522370284471593576438872253570205239180305111239276315296422188714763 : Int) * 17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH2)) = q11EdgeS004G023082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 1 4 q11EdgeS004G023082P02LogH2 q11EdgeS004G023082P02LogH1 q11EdgeS004G023082P02LogH2_exact hBridge32
theorem q11EdgeS004G023082P02LogH0_exact : hsum (q11EdgeS004G023082P02LogY ^ 2) 0 6 = q11EdgeS004G023082P02LogH0 := by
  have hBridge1 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt2 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge6 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge8 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P02LogH0 = N3.frac (249252233221148297721078856548558494992668360829573293446916271746771615367257734718251115423248903147521896427148) (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P02LogH1 = N3.frac (5756823860984025139342522370284471593576438872253570205239180305111239276315296422188714763) (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385) := rfl
  have hInt19 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (288429045861986747041 : Int) * (5756823860984025139342522370284471593576438872253570205239180305111239276315296422188714763 : Int) * (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 : Int) = (1660435213419141004414185482280714127514164949167498226812428306098683129798223075383025128501607346978983266283 : Int) * 14509588802523465138849 * 17064012039036469262813050880519682594493256303225868236878624251825071422249241070474896385 := rfl
  have hBridge23 : ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH1) = N3.frac (1660435213419141004414185482280714127514164949167498226812428306098683129798223075383025128501607346978983266283) (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 + (1660435213419141004414185482280714127514164949167498226812428306098683129798223075383025128501607346978983266283 : Int) * 1) * (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 : Int) = (249252233221148297721078856548558494992668360829573293446916271746771615367257734718251115423248903147521896427148 : Int) * 1 * 247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH1)) = N3.frac (249252233221148297721078856548558494992668360829573293446916271746771615367257734718251115423248903147521896427148) (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249252233221148297721078856548558494992668360829573293446916271746771615367257734718251115423248903147521896427148 : Int) * 247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 = (249252233221148297721078856548558494992668360829573293446916271746771615367257734718251115423248903147521896427148 : Int) * 247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P02LogY ^ 2) * q11EdgeS004G023082P02LogH1)) = q11EdgeS004G023082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 0 5 q11EdgeS004G023082P02LogH1 q11EdgeS004G023082P02LogH0 q11EdgeS004G023082P02LogH1_exact hBridge32
theorem q11EdgeS004G023082P02LogP0_exact : (q11EdgeS004G023082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P02LogP0 := by
  have hBridge1 : q11EdgeS004G023082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082P02LogP1_exact : (q11EdgeS004G023082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P02LogP1 := by
  have hBridge1 : q11EdgeS004G023082P02LogP1 = N3.frac (288429045861986747041) (14509588802523465138849) := rfl
  have hBridge2 : q11EdgeS004G023082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt4 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge8 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge10 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (288429045861986747041 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 1 * 14509588802523465138849 := rfl
  have hBridge15 : (q11EdgeS004G023082P02LogP0 * (q11EdgeS004G023082P02LogY ^ 2)) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (288429045861986747041 : Int) * 14509588802523465138849 = (288429045861986747041 : Int) * 14509588802523465138849 := rfl
  have hBridge19 : (q11EdgeS004G023082P02LogP0 * (q11EdgeS004G023082P02LogY ^ 2)) = q11EdgeS004G023082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 0 q11EdgeS004G023082P02LogP0 q11EdgeS004G023082P02LogP1 q11EdgeS004G023082P02LogP0_exact hBridge19
theorem q11EdgeS004G023082P02LogP2_exact : (q11EdgeS004G023082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P02LogP2 := by
  have hBridge1 : q11EdgeS004G023082P02LogP2 = N3.frac (83191314496856054246405563764324922255681) (210528167218314323038035666889386202849044801) := rfl
  have hBridge2 : q11EdgeS004G023082P02LogP1 = N3.frac (288429045861986747041) (14509588802523465138849) := rfl
  have hBridge3 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt4 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge8 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge10 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge9.trans hBridge8
  have hInt11 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210528167218314323038035666889386202849044801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (288429045861986747041 : Int) * (288429045861986747041 : Int) * (210528167218314323038035666889386202849044801 : Int) = (83191314496856054246405563764324922255681 : Int) * 14509588802523465138849 * 14509588802523465138849 := rfl
  have hBridge15 : (q11EdgeS004G023082P02LogP1 * (q11EdgeS004G023082P02LogY ^ 2)) = N3.frac (83191314496856054246405563764324922255681) (210528167218314323038035666889386202849044801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210528167218314323038035666889386202849044801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210528167218314323038035666889386202849044801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83191314496856054246405563764324922255681 : Int) * 210528167218314323038035666889386202849044801 = (83191314496856054246405563764324922255681 : Int) * 210528167218314323038035666889386202849044801 := rfl
  have hBridge19 : (q11EdgeS004G023082P02LogP1 * (q11EdgeS004G023082P02LogY ^ 2)) = q11EdgeS004G023082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 1 q11EdgeS004G023082P02LogP1 q11EdgeS004G023082P02LogP2 q11EdgeS004G023082P02LogP1_exact hBridge19
theorem q11EdgeS004G023082P02LogP3_exact : (q11EdgeS004G023082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P02LogP3 := by
  have hBridge1 : q11EdgeS004G023082P02LogP3 = N3.frac (23994791464332657793968687260716608971919459155184689272189921) (3054677137686641147153453329579671001388267801584678518142486574049) := rfl
  have hBridge2 : q11EdgeS004G023082P02LogP2 = N3.frac (83191314496856054246405563764324922255681) (210528167218314323038035666889386202849044801) := rfl
  have hBridge3 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt4 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge8 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge10 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge9.trans hBridge8
  have hInt11 : (210528167218314323038035666889386202849044801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3054677137686641147153453329579671001388267801584678518142486574049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83191314496856054246405563764324922255681 : Int) * (288429045861986747041 : Int) * (3054677137686641147153453329579671001388267801584678518142486574049 : Int) = (23994791464332657793968687260716608971919459155184689272189921 : Int) * 210528167218314323038035666889386202849044801 * 14509588802523465138849 := rfl
  have hBridge15 : (q11EdgeS004G023082P02LogP2 * (q11EdgeS004G023082P02LogY ^ 2)) = N3.frac (23994791464332657793968687260716608971919459155184689272189921) (3054677137686641147153453329579671001388267801584678518142486574049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3054677137686641147153453329579671001388267801584678518142486574049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3054677137686641147153453329579671001388267801584678518142486574049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23994791464332657793968687260716608971919459155184689272189921 : Int) * 3054677137686641147153453329579671001388267801584678518142486574049 = (23994791464332657793968687260716608971919459155184689272189921 : Int) * 3054677137686641147153453329579671001388267801584678518142486574049 := rfl
  have hBridge19 : (q11EdgeS004G023082P02LogP2 * (q11EdgeS004G023082P02LogY ^ 2)) = q11EdgeS004G023082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 2 q11EdgeS004G023082P02LogP2 q11EdgeS004G023082P02LogP3 q11EdgeS004G023082P02LogP2_exact hBridge19
theorem q11EdgeS004G023082P02LogP4_exact : (q11EdgeS004G023082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P02LogP4 := by
  have hBridge1 : q11EdgeS004G023082P02LogP4 = N3.frac (6920794807714812290093455894237061462687328255311676636425200287958804829136773761) (44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601) := rfl
  have hBridge2 : q11EdgeS004G023082P02LogP3 = N3.frac (23994791464332657793968687260716608971919459155184689272189921) (3054677137686641147153453329579671001388267801584678518142486574049) := rfl
  have hBridge3 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt4 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge8 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge10 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge9.trans hBridge8
  have hInt11 : (3054677137686641147153453329579671001388267801584678518142486574049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23994791464332657793968687260716608971919459155184689272189921 : Int) * (288429045861986747041 : Int) * (44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601 : Int) = (6920794807714812290093455894237061462687328255311676636425200287958804829136773761 : Int) * 3054677137686641147153453329579671001388267801584678518142486574049 * 14509588802523465138849 := rfl
  have hBridge15 : (q11EdgeS004G023082P02LogP3 * (q11EdgeS004G023082P02LogY ^ 2)) = N3.frac (6920794807714812290093455894237061462687328255311676636425200287958804829136773761) (44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6920794807714812290093455894237061462687328255311676636425200287958804829136773761 : Int) * 44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601 = (6920794807714812290093455894237061462687328255311676636425200287958804829136773761 : Int) * 44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601 := rfl
  have hBridge19 : (q11EdgeS004G023082P02LogP3 * (q11EdgeS004G023082P02LogY ^ 2)) = q11EdgeS004G023082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 3 q11EdgeS004G023082P02LogP3 q11EdgeS004G023082P02LogP4 q11EdgeS004G023082P02LogP3_exact hBridge19
theorem q11EdgeS004G023082P02LogP5_exact : (q11EdgeS004G023082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P02LogP5 := by
  have hBridge1 : q11EdgeS004G023082P02LogP5 = N3.frac (1996158242995775344426252581094002317444421571005694550480410806405521923343814486748097675313953191201) (643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249) := rfl
  have hBridge2 : q11EdgeS004G023082P02LogP4 = N3.frac (6920794807714812290093455894237061462687328255311676636425200287958804829136773761) (44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601) := rfl
  have hBridge3 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt4 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge8 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge10 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge9.trans hBridge8
  have hInt11 : (44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6920794807714812290093455894237061462687328255311676636425200287958804829136773761 : Int) * (288429045861986747041 : Int) * (643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249 : Int) = (1996158242995775344426252581094002317444421571005694550480410806405521923343814486748097675313953191201 : Int) * 44322109192302517565748184105245928816865600787599657758126296757987198499348678105129601 * 14509588802523465138849 := rfl
  have hBridge15 : (q11EdgeS004G023082P02LogP4 * (q11EdgeS004G023082P02LogY ^ 2)) = N3.frac (1996158242995775344426252581094002317444421571005694550480410806405521923343814486748097675313953191201) (643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1996158242995775344426252581094002317444421571005694550480410806405521923343814486748097675313953191201 : Int) * 643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249 = (1996158242995775344426252581094002317444421571005694550480410806405521923343814486748097675313953191201 : Int) * 643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249 := rfl
  have hBridge19 : (q11EdgeS004G023082P02LogP4 * (q11EdgeS004G023082P02LogY ^ 2)) = q11EdgeS004G023082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 4 q11EdgeS004G023082P02LogP4 q11EdgeS004G023082P02LogP5 q11EdgeS004G023082P02LogP4_exact hBridge19
theorem q11EdgeS004G023082P02LogP6_exact : (q11EdgeS004G023082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P02LogP6 := by
  have hBridge1 : q11EdgeS004G023082P02LogP6 = N3.frac (575750017416811372086416516741344976547330468951804567059818628554694645883459067672863378918087311651615552726491093986241) (9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401) := rfl
  have hBridge2 : q11EdgeS004G023082P02LogP5 = N3.frac (1996158242995775344426252581094002317444421571005694550480410806405521923343814486748097675313953191201) (643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249) := rfl
  have hBridge3 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hInt4 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge8 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge10 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge9.trans hBridge8
  have hInt11 : (643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1996158242995775344426252581094002317444421571005694550480410806405521923343814486748097675313953191201 : Int) * (288429045861986747041 : Int) * (9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401 : Int) = (575750017416811372086416516741344976547330468951804567059818628554694645883459067672863378918087311651615552726491093986241 : Int) * 643095579240854952510817327444877352896504404884170896675594398547202421395998731539917117648694274806604969249 * 14509588802523465138849 := rfl
  have hBridge15 : (q11EdgeS004G023082P02LogP5 * (q11EdgeS004G023082P02LogY ^ 2)) = N3.frac (575750017416811372086416516741344976547330468951804567059818628554694645883459067672863378918087311651615552726491093986241) (9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (575750017416811372086416516741344976547330468951804567059818628554694645883459067672863378918087311651615552726491093986241 : Int) * 9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401 = (575750017416811372086416516741344976547330468951804567059818628554694645883459067672863378918087311651615552726491093986241 : Int) * 9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401 := rfl
  have hBridge19 : (q11EdgeS004G023082P02LogP5 * (q11EdgeS004G023082P02LogY ^ 2)) = q11EdgeS004G023082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02LogY ^ 2) 5 q11EdgeS004G023082P02LogP5 q11EdgeS004G023082P02LogP6 q11EdgeS004G023082P02LogP5_exact hBridge19
def q11EdgeS004G023082P02LogPositive : QI := ⟨((1212124633135 : Rat) / 1099511627776), ((1212124633177 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082P02LogPositive_exact : logPos q11EdgeS004G023082P02LogArgument q11EdgeS004G023082P02LogK = q11EdgeS004G023082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082P02LogArgument q11EdgeS004G023082P02LogK q11EdgeS004G023082P02LogDown q11EdgeS004G023082P02LogUp q11EdgeS004G023082P02LogY q11EdgeS004G023082P02LogH0 q11EdgeS004G023082P02LogP6 q11EdgeS004G023082P02LogPositive
    q11EdgeS004G023082P02LogDown_exact q11EdgeS004G023082P02LogUp_exact q11EdgeS004G023082P02LogY_exact q11EdgeS004G023082P02LogH0_exact q11EdgeS004G023082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P02LogDown = N3.frac (51736277807) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G023082P02LogUp = N3.frac (827780444913) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082P02LogY = N3.frac (-16983198929) (120455754543) := rfl
  have hBridge7 : q11EdgeS004G023082P02LogH0 = N3.frac (249252233221148297721078856548558494992668360829573293446916271746771615367257734718251115423248903147521896427148) (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865) := rfl
  have hBridge8 : q11EdgeS004G023082P02LogP6 = N3.frac (575750017416811372086416516741344976547330468951804567059818628554694645883459067672863378918087311651615552726491093986241) (9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (51736277807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51736277806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (120455754543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120455754542 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-16983198929 : Int) * 1 < (0 : Int) * 120455754543 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16983198928 rfl
  have hBridge16 : q11EdgeS004G023082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G023082P02LogY) = N3.frac (16983198929) (120455754543) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16983198929) (120455754543))
  have hInt18 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-16983198929 : Int) * (249252233221148297721078856548558494992668360829573293446916271746771615367257734718251115423248903147521896427148 : Int) * (29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695 : Int) = (-4233100260292263990006799577260023268653337168492994708794671144682444657312811501933968460209176153635418600405588840124492 : Int) * 120455754543 * 247591798007729156716664671066277780865154195880405795220103843440672932237459511642868090294747295800542913160865 := rfl
  have hBridge22 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogH0) = N3.frac (-4233100260292263990006799577260023268653337168492994708794671144682444657312811501933968460209176153635418600405588840124492) (29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4233100260292263990006799577260023268653337168492994708794671144682444657312811501933968460209176153635418600405588840124492 : Int) * (29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695 : Int) = (-8466200520584527980013599154520046537306674336985989417589342289364889314625623003867936920418352307270837200811177680248984 : Int) * 1 * 29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogH0)) = N3.frac (-8466200520584527980013599154520046537306674336985989417589342289364889314625623003867936920418352307270837200811177680248984) (29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1123978959389991828426307712224042014160937594518376266104509943782536168678704325841283422065363178114460454648501491663668542540882794291493743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16983198929 : Int) * (575750017416811372086416516741344976547330468951804567059818628554694645883459067672863378918087311651615552726491093986241 : Int) * (1123978959389991828426307712224042014160937594518376266104509943782536168678704325841283422065363178114460454648501491663668542540882794291493743 : Int) = (9778077079164922241013049482569520575718152938111355075907620411404338927889996296917111859204981609970206476184286577315166491935889 : Int) * 120455754543 * 9331052415505450796537689097891304005335930399978784400087936144044948176259786362154351110662181609231351794418035582548221160254401 := rfl
  have hBridge32 : ((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) = N3.frac (9778077079164922241013049482569520575718152938111355075907620411404338927889996296917111859204981609970206476184286577315166491935889) (1123978959389991828426307712224042014160937594518376266104509943782536168678704325841283422065363178114460454648501491663668542540882794291493743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (120455754543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-16983198929 : Int) * (-16983198929 : Int) * (14509588802523465138849 : Int) = (288429045861986747041 : Int) * 120455754543 * 120455754543 := rfl
  have hBridge37 : (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) = N3.frac (288429045861986747041) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G023082P02LogY ^ 2) = (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogY) := pow_two q11EdgeS004G023082P02LogY
  have hBridge39 : (q11EdgeS004G023082P02LogY ^ 2) = N3.frac (288429045861986747041) (14509588802523465138849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14509588802523465138849 - (288429045861986747041 : Int) * 1) * (14509588802523465138849 : Int) = (14221159756661478391808 : Int) * 1 * 14509588802523465138849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2)) = N3.frac (14221159756661478391808) (14509588802523465138849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1123978959389991828426307712224042014160937594518376266104509943782536168678704325841283422065363178114460454648501491663668542540882794291493743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14509588802523465138849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1101635929326354033596721228356629216602879029814296783754683825865931192199214327330122774726442406253640570539855749323146854566559684289888256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14221159756661478391808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9778077079164922241013049482569520575718152938111355075907620411404338927889996296917111859204981609970206476184286577315166491935889 : Int) * 14509588802523465138849 * (1101635929326354033596721228356629216602879029814296783754683825865931192199214327330122774726442406253640570539855749323146854566559684289888256 : Int) = (9778077079164922241013049482569520575718152938111355075907620411404338927889996296917111859204981609970206476184286577315166491935889 : Int) * 1123978959389991828426307712224042014160937594518376266104509943782536168678704325841283422065363178114460454648501491663668542540882794291493743 * (14221159756661478391808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) / ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2))) = N3.frac (9778077079164922241013049482569520575718152938111355075907620411404338927889996296917111859204981609970206476184286577315166491935889) (1101635929326354033596721228356629216602879029814296783754683825865931192199214327330122774726442406253640570539855749323146854566559684289888256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1101635929326354033596721228356629216602879029814296783754683825865931192199214327330122774726442406253640570539855749323146854566559684289888256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (550817964663177016798360614178314608301439514907148391877341912932965596099607163665061387363221203126820285269927874661573427283279842144944128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9778077079164922241013049482569520575718152938111355075907620411404338927889996296917111859204981609970206476184286577315166491935889 : Int) * (550817964663177016798360614178314608301439514907148391877341912932965596099607163665061387363221203126820285269927874661573427283279842144944128 : Int) = (9778077079164922241013049482569520575718152938111355075907620411404338927889996296917111859204981609970206476184286577315166491935889 : Int) * 1 * 1101635929326354033596721228356629216602879029814296783754683825865931192199214327330122774726442406253640570539855749323146854566559684289888256 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) / ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2)))) = N3.frac (9778077079164922241013049482569520575718152938111355075907620411404338927889996296917111859204981609970206476184286577315166491935889) (550817964663177016798360614178314608301439514907148391877341912932965596099607163665061387363221203126820285269927874661573427283279842144944128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G023082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G023082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G023082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G023082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827780444913 : Int) * 68719476736 - (51736277807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS004G023082P02LogUp - q11EdgeS004G023082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827780444912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (51736277807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (827780444912 : Int) = (1 : Int) * 1099511627776 * (51736277807 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G023082P02LogUp - q11EdgeS004G023082P02LogDown) / q11EdgeS004G023082P02LogDown) = N3.frac (1) (827780444912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (550817964663177016798360614178314608301439514907148391877341912932965596099607163665061387363221203126820285269927874661573427283279842144944128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (212064916395323151467368836458651124196054213239252130872776636479191754498348758011048634134840163203825809828922231744705769504062739225803489280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8466200520584527980013599154520046537306674336985989417589342289364889314625623003867936920418352307270837200811177680248984 : Int) * 550817964663177016798360614178314608301439514907148391877341912932965596099607163665061387363221203126820285269927874661573427283279842144944128 - (9778077079164922241013049482569520575718152938111355075907620411404338927889996296917111859204981609970206476184286577315166491935889 : Int) * 29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695) * (212064916395323151467368836458651124196054213239252130872776636479191754498348758011048634134840163203825809828922231744705769504062739225803489280 : Int) = (-60199595071346133480831332361451166873936614716120525409871726721124221561529602504524157229107437862655365897531674612537273075111112090068278801 : Int) * 29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695 * 550817964663177016798360614178314608301439514907148391877341912932965596099607163665061387363221203126820285269927874661573427283279842144944128 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) / ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2))))) = N3.frac (-60199595071346133480831332361451166873936614716120525409871726721124221561529602504524157229107437862655365897531674612537273075111112090068278801) (212064916395323151467368836458651124196054213239252130872776636479191754498348758011048634134840163203825809828922231744705769504062739225803489280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G023082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (212064916395323151467368836458651124196054213239252130872776636479191754498348758011048634134840163203825809828922231744705769504062739225803489280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (20224086417705836436020740171303856296163007091450894439008391998213935327372432519059050954326645203001576407329772161932541799932741091328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-60199595071346133480831332361451166873936614716120525409871726721124221561529602504524157229107437862655365897531674612537273075111112090068278801 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 212064916395323151467368836458651124196054213239252130872776636479191754498348758011048634134840163203825809828922231744705769504062739225803489280) * (20224086417705836436020740171303856296163007091450894439008391998213935327372432519059050954326645203001576407329772161932541799932741091328000000000000000000000 : Int) = (22295456191907061789583847650636488077747175586750123771911570216390280629022123617983186321055748918421219945978719938222333224074360284611592403882093092980927 : Int) * 212064916395323151467368836458651124196054213239252130872776636479191754498348758011048634134840163203825809828922231744705769504062739225803489280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) / ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2))))) + ((q11EdgeS004G023082P02LogK : Rat) * L2.lo)) = N3.frac (22295456191907061789583847650636488077747175586750123771911570216390280629022123617983186321055748918421219945978719938222333224074360284611592403882093092980927) (20224086417705836436020740171303856296163007091450894439008391998213935327372432519059050954326645203001576407329772161932541799932741091328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (550817964663177016798360614178314608301439514907148391877341912932965596099607163665061387363221203126820285269927874661573427283279842144944128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8466200520584527980013599154520046537306674336985989417589342289364889314625623003867936920418352307270837200811177680248984 : Int) * 550817964663177016798360614178314608301439514907148391877341912932965596099607163665061387363221203126820285269927874661573427283279842144944128 + (9778077079164922241013049482569520575718152938111355075907620411404338927889996296917111859204981609970206476184286577315166491935889 : Int) * 29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695) * (70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760 : Int) = (-20066531687939004709958114078623706257452694624272515882508661104225117948249420510016286693493753910355843352618205208625124136859477963759214757 : Int) * 29823856847679059718286939415599390456547756000816702252267551224460599308339494724353969361071240785163211833843318713559695 * 550817964663177016798360614178314608301439514907148391877341912932965596099607163665061387363221203126820285269927874661573427283279842144944128 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) / ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2))))) = N3.frac (-20066531687939004709958114078623706257452694624272515882508661104225117948249420510016286693493753910355843352618205208625124136859477963759214757) (70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827780444912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20066531687939004709958114078623706257452694624272515882508661104225117948249420510016286693493753910355843352618205208625124136859477963759214757 : Int) * 827780444912 + (1 : Int) * 70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760) * (70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760 : Int) = (-20066531687853609716757202601960990672163406134773577801784864113915745498682045157169701126889577354933452022819260304059339310284248842580058277 : Int) * 70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760 * 827780444912 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) / ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2))))) + ((q11EdgeS004G023082P02LogUp - q11EdgeS004G023082P02LogDown) / q11EdgeS004G023082P02LogDown)) = N3.frac (-20066531687853609716757202601960990672163406134773577801784864113915745498682045157169701126889577354933452022819260304059339310284248842580058277) (70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G023082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6741362139235278812006913390434618765387669030483631479669463999404645109124144173019683651442215067667192135776590720644180599977580363776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20066531687853609716757202601960990672163406134773577801784864113915745498682045157169701126889577354933452022819260304059339310284248842580058277 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760) * (6741362139235278812006913390434618765387669030483631479669463999404645109124144173019683651442215067667192135776590720644180599977580363776000000000000000000000 : Int) = (7431818730883175422723470711056292927630721978036183423851925828236644691969682161155599376529341796007207182505588417249715156287707459888024860189400416981611 : Int) * 70688305465107717155789612152883708065351404413084043624258878826397251499449586003682878044946721067941936609640743914901923168020913075267829760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) / ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2))))) + ((q11EdgeS004G023082P02LogUp - q11EdgeS004G023082P02LogDown) / q11EdgeS004G023082P02LogDown)) + ((q11EdgeS004G023082P02LogK : Rat) * L2.hi)) = N3.frac (7431818730883175422723470711056292927630721978036183423851925828236644691969682161155599376529341796007207182505588417249715156287707459888024860189400416981611) (6741362139235278812006913390434618765387669030483631479669463999404645109124144173019683651442215067667192135776590720644180599977580363776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20224086417705836436020740171303856296163007091450894439008391998213935327372432519059050954326645203001576407329772161932541799932741091328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1212124633135 : Int) * 20224086417705836436020740171303856296163007091450894439008391998213935327372432519059050954326645203001576407329772161932541799932741091328000000000000000000000 ≤ (22295456191907061789583847650636488077747175586750123771911570216390280629022123617983186321055748918421219945978719938222333224074360284611592403882093092980927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20008387614792352595674501226469393490797669473304731730062075385630435647991544648646978492473571261509737986045721137159664398287077958556998241425565891428352 rfl
  have hInt115 : (22295456191907061789583847650636488077747175586750123771911570216390280629022123617983186321055748918421219945978719938222333224074360284611592403882093092980927 : Int) * 1099511627776 < ((1212124633135 : Int)+1) * 20224086417705836436020740171303856296163007091450894439008391998213935327372432519059050954326645203001576407329772161932541799932741091328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215698802913483840346238944834462805365337618146162708946316612583499679380887870412072461853073941491838421284051024772877401645663132771001758574434108571647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) / ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2))))) + ((q11EdgeS004G023082P02LogK : Rat) * L2.lo))) = N3.frac (1212124633135) 1099511627776 := root129_rdn_cert (1212124633135 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6741362139235278812006913390434618765387669030483631479669463999404645109124144173019683651442215067667192135776590720644180599977580363776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1212124633177 : Int)-1) * 6741362139235278812006913390434618765387669030483631479669463999404645109124144173019683651442215067667192135776590720644180599977580363776000000000000000000000 < (7431818730883175422723470711056292927630721978036183423851925828236644691969682161155599376529341796007207182505588417249715156287707459888024860189400416981611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2389723968475222877200059020597360087995187019224759389996853712569602287120705472748145296760421036286217718212888395315278334735802483826472136904263268827135 rfl
  have hInt119 : (7431818730883175422723470711056292927630721978036183423851925828236644691969682161155599376529341796007207182505588417249715156287707459888024860189400416981611 : Int) * 1099511627776 ≤ (1212124633177 : Int) * 6741362139235278812006913390434618765387669030483631479669463999404645109124144173019683651442215067667192135776590720644180599977580363776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4351638170760055934806854369837258677392482011258872089672610286835042822003438700271538354681794031380974417563702325328902265241777879949527863095736731172864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) / ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2))))) + ((q11EdgeS004G023082P02LogUp - q11EdgeS004G023082P02LogDown) / q11EdgeS004G023082P02LogDown)) + ((q11EdgeS004G023082P02LogK : Rat) * L2.hi))) = N3.frac (1212124633177) 1099511627776 := root129_rup_cert (1212124633177 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G023082P02LogPositive.lo = N3.frac (1212124633135) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G023082P02LogPositive.hi = N3.frac (1212124633177) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1212124633135 : Int) * 1099511627776 = (1212124633135 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) / ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2))))) + ((q11EdgeS004G023082P02LogK : Rat) * L2.lo))) = q11EdgeS004G023082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1212124633177 : Int) * 1099511627776 = (1212124633177 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G023082P02LogY * q11EdgeS004G023082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P02LogY) * q11EdgeS004G023082P02LogP6) / ((1 : Rat) - (q11EdgeS004G023082P02LogY ^ 2))))) + ((q11EdgeS004G023082P02LogUp - q11EdgeS004G023082P02LogDown) / q11EdgeS004G023082P02LogDown)) + ((q11EdgeS004G023082P02LogK : Rat) * L2.hi))) = q11EdgeS004G023082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G023082P02LogValue : QI := ⟨((1212124633135 : Rat) / 1099511627776), ((1212124633177 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082P02LogValue_exact : logI q11EdgeS004G023082P02LogArgument = q11EdgeS004G023082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082P02LogArgument q11EdgeS004G023082P02LogK q11EdgeS004G023082P02LogPositive q11EdgeS004G023082P02LogValue q11EdgeS004G023082P02LogK_exact q11EdgeS004G023082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P02LogArgument = N3.frac (401620586775848612696221912898419870693001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (401620586775848612696221912898419870693001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401620586775848612696221912898419870693000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P02LogPositive.lo = N3.frac (1212124633135) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G023082P02LogPositive.hi = N3.frac (1212124633177) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G023082P02LogValue.lo = N3.frac (1212124633135) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G023082P02LogValue.hi = N3.frac (1212124633177) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1212124633135 : Int) * 1099511627776 = (1212124633135 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G023082P02LogPositive.lo = q11EdgeS004G023082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1212124633177 : Int) * 1099511627776 = (1212124633177 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G023082P02LogPositive.hi = q11EdgeS004G023082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082P02AtanMagnitude : Rat := ((561490173199404221501 : Rat) / 293852636837500000000)
def q11EdgeS004G023082P02AtanReduced : Rat := ((293852636837500000000 : Rat) / 561490173199404221501)
def q11EdgeS004G023082P02AtanRatio : Rat := ((26215100475595778499 : Rat) / 1416832983236308443002)
def q11EdgeS004G023082P02AtanDown : Rat := ((20343828903 : Rat) / 1099511627776)
def q11EdgeS004G023082P02AtanUp : Rat := ((2542978613 : Rat) / 137438953472)
def q11EdgeS004G023082P02AtanIndex : Nat := 2
theorem q11EdgeS004G023082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082P02AtanArgument = q11EdgeS004G023082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082P02AtanArgument = N3.frac (561490173199404221501) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (0 : Int) * 293852636837500000000 ≤ (561490173199404221501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561490173199404221501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082P02AtanMagnitude = N3.frac (561490173199404221501) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (561490173199404221501 : Int) * 293852636837500000000 = (561490173199404221501 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082P02AtanArgument = q11EdgeS004G023082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082P02AtanMagnitude = q11EdgeS004G023082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G023082P02AtanMagnitude = N3.frac (561490173199404221501) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (1 : Int) * 293852636837500000000 < (561490173199404221501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267637536361904221500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (561490173199404221501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (561490173199404221501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293852636837500000000 * (561490173199404221501 : Int) = (293852636837500000000 : Int) * 1 * (561490173199404221501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082P02AtanMagnitude) = N3.frac (293852636837500000000) (561490173199404221501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082P02AtanReduced = N3.frac (293852636837500000000) (561490173199404221501) := rfl
  have hInt14 : (561490173199404221501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (561490173199404221501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293852636837500000000 : Int) * 561490173199404221501 = (293852636837500000000 : Int) * 561490173199404221501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082P02AtanMagnitude) = q11EdgeS004G023082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082P02AtanIndex_exact : atIdx q11EdgeS004G023082P02AtanReduced = q11EdgeS004G023082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G023082P02AtanReduced = N3.frac (293852636837500000000) (561490173199404221501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (561490173199404221501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561490173199404221500 rfl
  have hInt12 : (1 : Int) * 561490173199404221501 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1789330921500595778499 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (561490173199404221501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561490173199404221500 rfl
  have hInt24 : (3 : Int) * 561490173199404221501 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666350575101787335497 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (561490173199404221501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561490173199404221500 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (293852636837500000000 : Int) * 8 < (5 : Int) * 561490173199404221501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456629771297021107504 rfl
  have hBridge37 : q11EdgeS004G023082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G023082P02AtanIndex]
theorem q11EdgeS004G023082P02AtanRatio_exact : (q11EdgeS004G023082P02AtanReduced - (q11EdgeS004G023082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082P02AtanReduced * ((q11EdgeS004G023082P02AtanIndex : Rat) / 4)) = q11EdgeS004G023082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G023082P02AtanReduced = N3.frac (293852636837500000000) (561490173199404221501) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G023082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G023082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G023082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (561490173199404221501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1122980346398808443002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293852636837500000000 : Int) * 2 - (1 : Int) * 561490173199404221501) * (1122980346398808443002 : Int) = (26215100475595778499 : Int) * 561490173199404221501 * 2 := rfl
  have hBridge16 : (q11EdgeS004G023082P02AtanReduced - ((q11EdgeS004G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (26215100475595778499) (1122980346398808443002) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (561490173199404221501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (561490173199404221501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293852636837500000000 : Int) * (1 : Int) * (561490173199404221501 : Int) = (146926318418750000000 : Int) * 561490173199404221501 * 2 := rfl
  have hBridge22 : (q11EdgeS004G023082P02AtanReduced * ((q11EdgeS004G023082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (146926318418750000000) (561490173199404221501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (561490173199404221501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (561490173199404221501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 561490173199404221501 + (146926318418750000000 : Int) * 1) * (561490173199404221501 : Int) = (708416491618154221501 : Int) * 1 * 561490173199404221501 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082P02AtanReduced * ((q11EdgeS004G023082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (708416491618154221501) (561490173199404221501) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1122980346398808443002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (561490173199404221501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1416832983236308443002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (708416491618154221501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26215100475595778499 : Int) * 561490173199404221501 * (1416832983236308443002 : Int) = (26215100475595778499 : Int) * 1122980346398808443002 * (708416491618154221501 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P02AtanReduced - ((q11EdgeS004G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P02AtanReduced * ((q11EdgeS004G023082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26215100475595778499) (1416832983236308443002) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082P02AtanRatio = N3.frac (26215100475595778499) (1416832983236308443002) := rfl
  have hInt35 : (1416832983236308443002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1416832983236308443002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26215100475595778499 : Int) * 1416832983236308443002 = (26215100475595778499 : Int) * 1416832983236308443002 := rfl
  have hBridge38 : ((q11EdgeS004G023082P02AtanReduced - ((q11EdgeS004G023082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P02AtanReduced * ((q11EdgeS004G023082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082P02AtanDown_exact : rdn q11EdgeS004G023082P02AtanRatio = q11EdgeS004G023082P02AtanDown := by
  have hBridge1 : q11EdgeS004G023082P02AtanRatio = N3.frac (26215100475595778499) (1416832983236308443002) := rfl
  have hInt2 : 0 < (1416832983236308443002 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20343828903 : Int) * 1416832983236308443002 ≤ (26215100475595778499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1147179999062416301418 rfl
  have hInt4 : (26215100475595778499 : Int) * 1099511627776 < ((20343828903 : Int)+1) * 1416832983236308443002 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269652984173892141583 rfl
  have hBridge5 : (rdn q11EdgeS004G023082P02AtanRatio) = N3.frac (20343828903) 1099511627776 := root129_rdn_cert (20343828903 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20343828903 : Int) * 1099511627776 = (20343828903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082P02AtanRatio) = q11EdgeS004G023082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082P02AtanUp_exact : rup q11EdgeS004G023082P02AtanRatio = q11EdgeS004G023082P02AtanUp := by
  have hBridge1 : q11EdgeS004G023082P02AtanRatio = N3.frac (26215100475595778499) (1416832983236308443002) := rfl
  have hInt2 : 0 < (1416832983236308443002 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20343828904 : Int)-1) * 1416832983236308443002 < (26215100475595778499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147179999062416301417 rfl
  have hInt4 : (26215100475595778499 : Int) * 1099511627776 ≤ (20343828904 : Int) * 1416832983236308443002 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269652984173892141584 rfl
  have hBridge5 : (rup q11EdgeS004G023082P02AtanRatio) = N3.frac (20343828904) 1099511627776 := root129_rup_cert (20343828904 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P02AtanUp = N3.frac (2542978613) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20343828904 : Int) * 137438953472 = (2542978613 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082P02AtanRatio) = q11EdgeS004G023082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082P02AtanH0 : Rat := ((994052776628633340684583798144165962243745904822257604842169424644984303710263924643634493367637300666945589163686461544397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G023082P02AtanH1 : Rat := ((822186131969899736590568500576932571638064059127838305657494560746305988504553259546953652606740521 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G023082P02AtanH2 : Rat := ((136013964790693116794016198134041743479558003440028411253224702887707662957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G023082P02AtanH3 : Rat := ((16072238524791800284459175296933748174860348710951 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G023082P02AtanH4 : Rat := ((13294459173391010078117255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G023082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P02AtanP1 : Rat := ((413871374434538183409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G023082P02AtanP2 : Rat := ((171289514576333706234717100772393722861281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G023082P02AtanP3 : Rat := ((70891826823932093382884207968577277688236737978749639442686929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G023082P02AtanP4 : Rat := ((29340097803796037217687465179829879965669414785424035247771220325709359297568960961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G023082P02AtanP5 : Rat := ((12143026604100841139743368833480215310799891074959871426109791202190951353509383021156330979896578896049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G023082P02AtanP6 : Rat := ((5025651110434377878694451805214210517850948138741151988415533536777835687832434294749698846498223764211011093508979107451041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G023082P02AtanH6_exact : hsum (-q11EdgeS004G023082P02AtanDown ^ 2) 6 0 = q11EdgeS004G023082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge8 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (-413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082P02AtanH5_exact : hsum (-q11EdgeS004G023082P02AtanDown ^ 2) 5 1 = q11EdgeS004G023082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge8 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (-413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-413871374434538183409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH6)) = q11EdgeS004G023082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P02AtanDown ^ 2) 5 0 q11EdgeS004G023082P02AtanH6 q11EdgeS004G023082P02AtanH5 q11EdgeS004G023082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_45737fcf0fa2fc31 : q11EdgeS004G023082P02AtanH4 = N3.frac (13294459173391010078117255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanH4_exact : hsum (-q11EdgeS004G023082P02AtanDown ^ 2) 4 2 = q11EdgeS004G023082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge8 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (-413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P02AtanH4 = N3.frac (13294459173391010078117255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45737fcf0fa2fc31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-413871374434538183409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-413871374434538183409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH5) = N3.frac (-413871374434538183409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-413871374434538183409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294459173391010078117255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH5)) = N3.frac (13294459173391010078117255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294459173391010078117255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294459173391010078117255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH5)) = q11EdgeS004G023082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P02AtanDown ^ 2) 4 1 q11EdgeS004G023082P02AtanH5 q11EdgeS004G023082P02AtanH4 q11EdgeS004G023082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ac790c55d018b1fc : q11EdgeS004G023082P02AtanH3 = N3.frac (16072238524791800284459175296933748174860348710951) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanH3_exact : hsum (-q11EdgeS004G023082P02AtanDown ^ 2) 3 3 = q11EdgeS004G023082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge8 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (-413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P02AtanH3 = N3.frac (16072238524791800284459175296933748174860348710951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac790c55d018b1fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P02AtanH4 = N3.frac (13294459173391010078117255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45737fcf0fa2fc31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-413871374434538183409 : Int) * (13294459173391010078117255 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-611355121161687968765408992195005907844180255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH4) = N3.frac (-611355121161687968765408992195005907844180255) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-611355121161687968765408992195005907844180255 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072238524791800284459175296933748174860348710951 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH4)) = N3.frac (16072238524791800284459175296933748174860348710951) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072238524791800284459175296933748174860348710951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072238524791800284459175296933748174860348710951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH4)) = q11EdgeS004G023082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P02AtanDown ^ 2) 3 2 q11EdgeS004G023082P02AtanH4 q11EdgeS004G023082P02AtanH3 q11EdgeS004G023082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2d49b48df6266eab : q11EdgeS004G023082P02AtanH2 = N3.frac (136013964790693116794016198134041743479558003440028411253224702887707662957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanH2_exact : hsum (-q11EdgeS004G023082P02AtanDown ^ 2) 2 4 = q11EdgeS004G023082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge8 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (-413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P02AtanH2 = N3.frac (136013964790693116794016198134041743479558003440028411253224702887707662957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2d49b48df6266eab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P02AtanH3 = N3.frac (16072238524791800284459175296933748174860348710951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac790c55d018b1fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-413871374434538183409 : Int) * (16072238524791800284459175296933748174860348710951 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-6651839448495316779541884632596447831651323878849704427794922364811959 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH3) = N3.frac (-6651839448495316779541884632596447831651323878849704427794922364811959) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-6651839448495316779541884632596447831651323878849704427794922364811959 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136013964790693116794016198134041743479558003440028411253224702887707662957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH3)) = N3.frac (136013964790693116794016198134041743479558003440028411253224702887707662957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136013964790693116794016198134041743479558003440028411253224702887707662957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136013964790693116794016198134041743479558003440028411253224702887707662957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH3)) = q11EdgeS004G023082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P02AtanDown ^ 2) 2 3 q11EdgeS004G023082P02AtanH3 q11EdgeS004G023082P02AtanH2 q11EdgeS004G023082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_058359bc75a92faa : q11EdgeS004G023082P02AtanH1 = N3.frac (822186131969899736590568500576932571638064059127838305657494560746305988504553259546953652606740521) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanH1_exact : hsum (-q11EdgeS004G023082P02AtanDown ^ 2) 1 5 = q11EdgeS004G023082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge8 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (-413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P02AtanH1 = N3.frac (822186131969899736590568500576932571638064059127838305657494560746305988504553259546953652606740521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_058359bc75a92faa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P02AtanH2 = N3.frac (136013964790693116794016198134041743479558003440028411253224702887707662957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2d49b48df6266eab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-413871374434538183409 : Int) * (136013964790693116794016198134041743479558003440028411253224702887707662957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-56292286550215043838285432781664161325727326491003590705486088416201973664450737295583621280413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH2) = N3.frac (-56292286550215043838285432781664161325727326491003590705486088416201973664450737295583621280413) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-56292286550215043838285432781664161325727326491003590705486088416201973664450737295583621280413 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822186131969899736590568500576932571638064059127838305657494560746305988504553259546953652606740521 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH2)) = N3.frac (822186131969899736590568500576932571638064059127838305657494560746305988504553259546953652606740521) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822186131969899736590568500576932571638064059127838305657494560746305988504553259546953652606740521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822186131969899736590568500576932571638064059127838305657494560746305988504553259546953652606740521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH2)) = q11EdgeS004G023082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P02AtanDown ^ 2) 1 4 q11EdgeS004G023082P02AtanH2 q11EdgeS004G023082P02AtanH1 q11EdgeS004G023082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_96f1f67736d0e29a : q11EdgeS004G023082P02AtanH0 = N3.frac (994052776628633340684583798144165962243745904822257604842169424644984303710263924643634493367637300666945589163686461544397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanH0_exact : hsum (-q11EdgeS004G023082P02AtanDown ^ 2) 0 6 = q11EdgeS004G023082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge8 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (-413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P02AtanH0 = N3.frac (994052776628633340684583798144165962243745904822257604842169424644984303710263924643634493367637300666945589163686461544397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96f1f67736d0e29a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P02AtanH1 = N3.frac (822186131969899736590568500576932571638064059127838305657494560746305988504553259546953652606740521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_058359bc75a92faa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-413871374434538183409 : Int) * (822186131969899736590568500576932571638064059127838305657494560746305988504553259546953652606740521 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-113426434826466332945083076993609373190825416993447597634427623165030766219935288778967645215764435877132045821323405363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH1) = N3.frac (-113426434826466332945083076993609373190825416993447597634427623165030766219935288778967645215764435877132045821323405363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-113426434826466332945083076993609373190825416993447597634427623165030766219935288778967645215764435877132045821323405363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994052776628633340684583798144165962243745904822257604842169424644984303710263924643634493367637300666945589163686461544397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH1)) = N3.frac (994052776628633340684583798144165962243745904822257604842169424644984303710263924643634493367637300666945589163686461544397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994052776628633340684583798144165962243745904822257604842169424644984303710263924643634493367637300666945589163686461544397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994052776628633340684583798144165962243745904822257604842169424644984303710263924643634493367637300666945589163686461544397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P02AtanDown ^ 2)) * q11EdgeS004G023082P02AtanH1)) = q11EdgeS004G023082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P02AtanDown ^ 2) 0 5 q11EdgeS004G023082P02AtanH1 q11EdgeS004G023082P02AtanH0 q11EdgeS004G023082P02AtanH1_exact hBridge33
theorem q11EdgeS004G023082P02AtanP0_exact : (q11EdgeS004G023082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G023082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f65c15284a533dfc : q11EdgeS004G023082P02AtanP1 = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanP1_exact : (q11EdgeS004G023082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G023082P02AtanP1 = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f65c15284a533dfc
  have hBridge2 : q11EdgeS004G023082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge10 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (413871374434538183409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P02AtanP0 * (q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (413871374434538183409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (413871374434538183409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P02AtanP0 * (q11EdgeS004G023082P02AtanDown ^ 2)) = q11EdgeS004G023082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02AtanDown ^ 2) 0 q11EdgeS004G023082P02AtanP0 q11EdgeS004G023082P02AtanP1 q11EdgeS004G023082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b9d8d4768d15f7de : q11EdgeS004G023082P02AtanP2 = N3.frac (171289514576333706234717100772393722861281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanP2_exact : (q11EdgeS004G023082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G023082P02AtanP2 = N3.frac (171289514576333706234717100772393722861281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9d8d4768d15f7de
  have hBridge2 : q11EdgeS004G023082P02AtanP1 = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f65c15284a533dfc
  have hBridge3 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge10 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (413871374434538183409 : Int) * (413871374434538183409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (171289514576333706234717100772393722861281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P02AtanP1 * (q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (171289514576333706234717100772393722861281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171289514576333706234717100772393722861281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (171289514576333706234717100772393722861281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P02AtanP1 * (q11EdgeS004G023082P02AtanDown ^ 2)) = q11EdgeS004G023082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02AtanDown ^ 2) 1 q11EdgeS004G023082P02AtanP1 q11EdgeS004G023082P02AtanP2 q11EdgeS004G023082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4a7552d66e2bc67e : q11EdgeS004G023082P02AtanP3 = N3.frac (70891826823932093382884207968577277688236737978749639442686929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanP3_exact : (q11EdgeS004G023082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G023082P02AtanP3 = N3.frac (70891826823932093382884207968577277688236737978749639442686929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a7552d66e2bc67e
  have hBridge2 : q11EdgeS004G023082P02AtanP2 = N3.frac (171289514576333706234717100772393722861281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9d8d4768d15f7de
  have hBridge3 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge10 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (171289514576333706234717100772393722861281 : Int) * (413871374434538183409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (70891826823932093382884207968577277688236737978749639442686929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P02AtanP2 * (q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (70891826823932093382884207968577277688236737978749639442686929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70891826823932093382884207968577277688236737978749639442686929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (70891826823932093382884207968577277688236737978749639442686929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P02AtanP2 * (q11EdgeS004G023082P02AtanDown ^ 2)) = q11EdgeS004G023082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02AtanDown ^ 2) 2 q11EdgeS004G023082P02AtanP2 q11EdgeS004G023082P02AtanP3 q11EdgeS004G023082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2a0e9a9dd7c89684 : q11EdgeS004G023082P02AtanP4 = N3.frac (29340097803796037217687465179829879965669414785424035247771220325709359297568960961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanP4_exact : (q11EdgeS004G023082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G023082P02AtanP4 = N3.frac (29340097803796037217687465179829879965669414785424035247771220325709359297568960961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a0e9a9dd7c89684
  have hBridge2 : q11EdgeS004G023082P02AtanP3 = N3.frac (70891826823932093382884207968577277688236737978749639442686929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a7552d66e2bc67e
  have hBridge3 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge10 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70891826823932093382884207968577277688236737978749639442686929 : Int) * (413871374434538183409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (29340097803796037217687465179829879965669414785424035247771220325709359297568960961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P02AtanP3 * (q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (29340097803796037217687465179829879965669414785424035247771220325709359297568960961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29340097803796037217687465179829879965669414785424035247771220325709359297568960961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (29340097803796037217687465179829879965669414785424035247771220325709359297568960961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P02AtanP3 * (q11EdgeS004G023082P02AtanDown ^ 2)) = q11EdgeS004G023082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02AtanDown ^ 2) 3 q11EdgeS004G023082P02AtanP3 q11EdgeS004G023082P02AtanP4 q11EdgeS004G023082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_644b86271c10d607 : q11EdgeS004G023082P02AtanP5 = N3.frac (12143026604100841139743368833480215310799891074959871426109791202190951353509383021156330979896578896049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanP5_exact : (q11EdgeS004G023082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G023082P02AtanP5 = N3.frac (12143026604100841139743368833480215310799891074959871426109791202190951353509383021156330979896578896049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_644b86271c10d607
  have hBridge2 : q11EdgeS004G023082P02AtanP4 = N3.frac (29340097803796037217687465179829879965669414785424035247771220325709359297568960961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a0e9a9dd7c89684
  have hBridge3 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge10 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29340097803796037217687465179829879965669414785424035247771220325709359297568960961 : Int) * (413871374434538183409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12143026604100841139743368833480215310799891074959871426109791202190951353509383021156330979896578896049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P02AtanP4 * (q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (12143026604100841139743368833480215310799891074959871426109791202190951353509383021156330979896578896049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12143026604100841139743368833480215310799891074959871426109791202190951353509383021156330979896578896049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12143026604100841139743368833480215310799891074959871426109791202190951353509383021156330979896578896049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P02AtanP4 * (q11EdgeS004G023082P02AtanDown ^ 2)) = q11EdgeS004G023082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02AtanDown ^ 2) 4 q11EdgeS004G023082P02AtanP4 q11EdgeS004G023082P02AtanP5 q11EdgeS004G023082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_626e44d356105991 : q11EdgeS004G023082P02AtanP6 = N3.frac (5025651110434377878694451805214210517850948138741151988415533536777835687832434294749698846498223764211011093508979107451041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanP6_exact : (q11EdgeS004G023082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G023082P02AtanP6 = N3.frac (5025651110434377878694451805214210517850948138741151988415533536777835687832434294749698846498223764211011093508979107451041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_626e44d356105991
  have hBridge2 : q11EdgeS004G023082P02AtanP5 = N3.frac (12143026604100841139743368833480215310799891074959871426109791202190951353509383021156330979896578896049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_644b86271c10d607
  have hBridge3 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20343828903 : Int) * (20343828903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (413871374434538183409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P02AtanDown ^ 2) = (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanDown) := pow_two q11EdgeS004G023082P02AtanDown
  have hBridge10 : (q11EdgeS004G023082P02AtanDown ^ 2) = N3.frac (413871374434538183409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12143026604100841139743368833480215310799891074959871426109791202190951353509383021156330979896578896049 : Int) * (413871374434538183409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5025651110434377878694451805214210517850948138741151988415533536777835687832434294749698846498223764211011093508979107451041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P02AtanP5 * (q11EdgeS004G023082P02AtanDown ^ 2)) = N3.frac (5025651110434377878694451805214210517850948138741151988415533536777835687832434294749698846498223764211011093508979107451041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5025651110434377878694451805214210517850948138741151988415533536777835687832434294749698846498223764211011093508979107451041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5025651110434377878694451805214210517850948138741151988415533536777835687832434294749698846498223764211011093508979107451041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P02AtanP5 * (q11EdgeS004G023082P02AtanDown ^ 2)) = q11EdgeS004G023082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P02AtanDown ^ 2) 5 q11EdgeS004G023082P02AtanP5 q11EdgeS004G023082P02AtanP6 q11EdgeS004G023082P02AtanP5_exact hBridge19
def q11EdgeS004G023082P02AtanSeries : QI := ⟨((317822868328954593780969887929054768477349087868575373991047865580785091786626781517304375920732463488252121669589689645871575256479271083958412450411649010553 : Rat) / (5005 * 2 ^ 520)), ((317822868344578945275380154606583636297475409401583413879256370882302147121981998836398846244744646512999209540543454406347653820916724037972513253895624619143 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G023082P02AtanShifted : QI := ⟨((789918664871898024063668602733485776926979150407383768093114452488739566552345104859072081339977404241924630791394606239981749966077782853612916332289730865673736581763618857 : Rat) / (477313995361328125 * 2 ^ 520)), ((157983732974677615667675840580381041315111340035599472933473225945824651231656705262236975856245923683147190283563288900590091650161636469580691759851906487117347843273014059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G023082P02AtanPositive : QI := ⟨((356713444324444538331723462261072257727764944718443339464033047980233507750225553684620934092640461905445628071944557641859446471165743428354947617450647827182317039663563989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1783567221623712745941519571470040813317110280579141360772839063861773997992748126523878043229957221774634844392190201625536034567588335713765846738729118901940542473211684823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G023082P02AtanValue : QI := ⟨((18702834079 : Rat) / 17179869184), ((598490690529 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bc53712d38dd37e5 : q11EdgeS004G023082P02AtanSeries.lo = N3.frac (317822868328954593780969887929054768477349087868575373991047865580785091786626781517304375920732463488252121669589689645871575256479271083958412450411649010553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b914d6e0e5a24f5 : q11EdgeS004G023082P02AtanSeries.hi = N3.frac (317822868344578945275380154606583636297475409401583413879256370882302147121981998836398846244744646512999209540543454406347653820916724037972513253895624619143) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanSeries_exact : atser q11EdgeS004G023082P02AtanRatio = q11EdgeS004G023082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082P02AtanRatio q11EdgeS004G023082P02AtanDown q11EdgeS004G023082P02AtanUp q11EdgeS004G023082P02AtanH0 q11EdgeS004G023082P02AtanP6 q11EdgeS004G023082P02AtanSeries
    q11EdgeS004G023082P02AtanDown_exact q11EdgeS004G023082P02AtanUp_exact q11EdgeS004G023082P02AtanH0_exact q11EdgeS004G023082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P02AtanDown = N3.frac (20343828903) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082P02AtanUp = N3.frac (2542978613) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G023082P02AtanH0 = N3.frac (994052776628633340684583798144165962243745904822257604842169424644984303710263924643634493367637300666945589163686461544397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96f1f67736d0e29a
  have hBridge7 : q11EdgeS004G023082P02AtanP6 = N3.frac (5025651110434377878694451805214210517850948138741151988415533536777835687832434294749698846498223764211011093508979107451041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_626e44d356105991
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (20343828903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20343828903 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G023082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (20343828903 : Int) * (994052776628633340684583798144165962243745904822257604842169424644984303710263924643634493367637300666945589163686461544397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (20222839608284993853608481679210801263523124669510931339099679094315512191802197367923385381140301522129108853556568234396701706306491 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanH0) = N3.frac (20222839608284993853608481679210801263523124669510931339099679094315512191802197367923385381140301522129108853556568234396701706306491) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20343828903 : Int) * (5025651110434377878694451805214210517850948138741151988415533536777835687832434294749698846498223764211011093508979107451041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (102240986316848941573408016540657382039382716190876301857443852339666747155910362226377344543936324952517424474981604856185630553238023 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanP6) = N3.frac (102240986316848941573408016540657382039382716190876301857443852339666747155910362226377344543936324952517424474981604856185630553238023) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (102240986316848941573408016540657382039382716190876301857443852339666747155910362226377344543936324952517424474981604856185630553238023 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (102240986316848941573408016540657382039382716190876301857443852339666747155910362226377344543936324952517424474981604856185630553238023 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanP6) / (13 : Rat)) = N3.frac (102240986316848941573408016540657382039382716190876301857443852339666747155910362226377344543936324952517424474981604856185630553238023) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((20222839608284993853608481679210801263523124669510931339099679094315512191802197367923385381140301522129108853556568234396701706306491 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (102240986316848941573408016540657382039382716190876301857443852339666747155910362226377344543936324952517424474981604856185630553238023 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (317822868328954593780969887929054768477349087868575373991047865580785091786626781517304375920732463488252121669589689645871575256479271083958412450411649010553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanH0) - ((q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanP6) / (13 : Rat))) = N3.frac (317822868328954593780969887929054768477349087868575373991047865580785091786626781517304375920732463488252121669589689645871575256479271083958412450411649010553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((20222839608284993853608481679210801263523124669510931339099679094315512191802197367923385381140301522129108853556568234396701706306491 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (102240986316848941573408016540657382039382716190876301857443852339666747155910362226377344543936324952517424474981604856185630553238023 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (317822868328954593781048613488518742162360612041311680175218190272252066539057013283605919316042514467166432224888520616085013673325006919697675385937642288263 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanH0) + ((q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanP6) / (13 : Rat))) = N3.frac (317822868328954593781048613488518742162360612041311680175218190272252066539057013283605919316042514467166432224888520616085013673325006919697675385937642288263) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2542978613 : Int) * 1099511627776 - (20343828903 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G023082P02AtanUp - q11EdgeS004G023082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((317822868328954593781048613488518742162360612041311680175218190272252066539057013283605919316042514467166432224888520616085013673325006919697675385937642288263 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (317822868344578945275380154606583636297475409401583413879256370882302147121981998836398846244744646512999209540543454406347653820916724037972513253895624619143 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanH0) + ((q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P02AtanUp - q11EdgeS004G023082P02AtanDown)) = N3.frac (317822868344578945275380154606583636297475409401583413879256370882302147121981998836398846244744646512999209540543454406347653820916724037972513253895624619143) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G023082P02AtanSeries.lo = N3.frac (317822868328954593780969887929054768477349087868575373991047865580785091786626781517304375920732463488252121669589689645871575256479271083958412450411649010553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc53712d38dd37e5
  have hBridge52 : q11EdgeS004G023082P02AtanSeries.hi = N3.frac (317822868344578945275380154606583636297475409401583413879256370882302147121981998836398846244744646512999209540543454406347653820916724037972513253895624619143) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b914d6e0e5a24f5
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (317822868328954593780969887929054768477349087868575373991047865580785091786626781517304375920732463488252121669589689645871575256479271083958412450411649010553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (317822868328954593780969887929054768477349087868575373991047865580785091786626781517304375920732463488252121669589689645871575256479271083958412450411649010553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanH0) - ((q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanP6) / (13 : Rat))) = q11EdgeS004G023082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (317822868344578945275380154606583636297475409401583413879256370882302147121981998836398846244744646512999209540543454406347653820916724037972513253895624619143 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (317822868344578945275380154606583636297475409401583413879256370882302147121981998836398846244744646512999209540543454406347653820916724037972513253895624619143 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanH0) + ((q11EdgeS004G023082P02AtanDown * q11EdgeS004G023082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P02AtanUp - q11EdgeS004G023082P02AtanDown)) = q11EdgeS004G023082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3ab43770ae4d1220 : q11EdgeS004G023082P02AtanShifted.lo = N3.frac (789918664871898024063668602733485776926979150407383768093114452488739566552345104859072081339977404241924630791394606239981749966077782853612916332289730865673736581763618857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f92424730fe656d3 : q11EdgeS004G023082P02AtanShifted.hi = N3.frac (157983732974677615667675840580381041315111340035599472933473225945824651231656705262236975856245923683147190283563288900590091650161636469580691759851906487117347843273014059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanShifted_exact : atanS q11EdgeS004G023082P02AtanReduced = q11EdgeS004G023082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082P02AtanReduced q11EdgeS004G023082P02AtanRatio q11EdgeS004G023082P02AtanIndex q11EdgeS004G023082P02AtanSeries q11EdgeS004G023082P02AtanShifted
    q11EdgeS004G023082P02AtanIndex_exact q11EdgeS004G023082P02AtanRatio_exact q11EdgeS004G023082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082P02AtanSeries.lo = N3.frac (317822868328954593780969887929054768477349087868575373991047865580785091786626781517304375920732463488252121669589689645871575256479271083958412450411649010553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc53712d38dd37e5
  have hBridge9 : q11EdgeS004G023082P02AtanSeries.hi = N3.frac (317822868344578945275380154606583636297475409401583413879256370882302147121981998836398846244744646512999209540543454406347653820916724037972513253895624619143) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b914d6e0e5a24f5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (317822868328954593780969887929054768477349087868575373991047865580785091786626781517304375920732463488252121669589689645871575256479271083958412450411649010553 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (789918664871898024063668602733485776926979150407383768093114452488739566552345104859072081339977404241924630791394606239981749966077782853612916332289730865673736581763618857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G023082P02AtanSeries.lo) = N3.frac (789918664871898024063668602733485776926979150407383768093114452488739566552345104859072081339977404241924630791394606239981749966077782853612916332289730865673736581763618857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (317822868344578945275380154606583636297475409401583413879256370882302147121981998836398846244744646512999209540543454406347653820916724037972513253895624619143 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (157983732974677615667675840580381041315111340035599472933473225945824651231656705262236975856245923683147190283563288900590091650161636469580691759851906487117347843273014059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G023082P02AtanSeries.hi) = N3.frac (157983732974677615667675840580381041315111340035599472933473225945824651231656705262236975856245923683147190283563288900590091650161636469580691759851906487117347843273014059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082P02AtanShifted.lo = N3.frac (789918664871898024063668602733485776926979150407383768093114452488739566552345104859072081339977404241924630791394606239981749966077782853612916332289730865673736581763618857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ab43770ae4d1220
  have hBridge21 : q11EdgeS004G023082P02AtanShifted.hi = N3.frac (157983732974677615667675840580381041315111340035599472933473225945824651231656705262236975856245923683147190283563288900590091650161636469580691759851906487117347843273014059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f92424730fe656d3
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (789918664871898024063668602733485776926979150407383768093114452488739566552345104859072081339977404241924630791394606239981749966077782853612916332289730865673736581763618857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (789918664871898024063668602733485776926979150407383768093114452488739566552345104859072081339977404241924630791394606239981749966077782853612916332289730865673736581763618857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G023082P02AtanSeries.lo) = q11EdgeS004G023082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (157983732974677615667675840580381041315111340035599472933473225945824651231656705262236975856245923683147190283563288900590091650161636469580691759851906487117347843273014059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (157983732974677615667675840580381041315111340035599472933473225945824651231656705262236975856245923683147190283563288900590091650161636469580691759851906487117347843273014059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G023082P02AtanSeries.hi) = q11EdgeS004G023082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2d4d5c53ea38b320 : q11EdgeS004G023082P02AtanPositive.lo = N3.frac (356713444324444538331723462261072257727764944718443339464033047980233507750225553684620934092640461905445628071944557641859446471165743428354947617450647827182317039663563989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5bdf2fc0c67de77 : q11EdgeS004G023082P02AtanPositive.hi = N3.frac (1783567221623712745941519571470040813317110280579141360772839063861773997992748126523878043229957221774634844392190201625536034567588335713765846738729118901940542473211684823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P02AtanPositive_exact : atanP q11EdgeS004G023082P02AtanMagnitude = q11EdgeS004G023082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082P02AtanMagnitude q11EdgeS004G023082P02AtanReduced q11EdgeS004G023082P02AtanShifted q11EdgeS004G023082P02AtanPositive
    q11EdgeS004G023082P02AtanReduced_exact q11EdgeS004G023082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P02AtanMagnitude = N3.frac (561490173199404221501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (1 : Int) * 293852636837500000000 < (561490173199404221501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267637536361904221500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082P02AtanShifted.lo = N3.frac (789918664871898024063668602733485776926979150407383768093114452488739566552345104859072081339977404241924630791394606239981749966077782853612916332289730865673736581763618857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ab43770ae4d1220
  have hBridge24 : q11EdgeS004G023082P02AtanShifted.hi = N3.frac (157983732974677615667675840580381041315111340035599472933473225945824651231656705262236975856245923683147190283563288900590091650161636469580691759851906487117347843273014059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f92424730fe656d3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (157983732974677615667675840580381041315111340035599472933473225945824651231656705262236975856245923683147190283563288900590091650161636469580691759851906487117347843273014059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (356713444324444538331723462261072257727764944718443339464033047980233507750225553684620934092640461905445628071944557641859446471165743428354947617450647827182317039663563989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P02AtanShifted.hi) = N3.frac (356713444324444538331723462261072257727764944718443339464033047980233507750225553684620934092640461905445628071944557641859446471165743428354947617450647827182317039663563989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (789918664871898024063668602733485776926979150407383768093114452488739566552345104859072081339977404241924630791394606239981749966077782853612916332289730865673736581763618857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1783567221623712745941519571470040813317110280579141360772839063861773997992748126523878043229957221774634844392190201625536034567588335713765846738729118901940542473211684823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P02AtanShifted.lo) = N3.frac (1783567221623712745941519571470040813317110280579141360772839063861773997992748126523878043229957221774634844392190201625536034567588335713765846738729118901940542473211684823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082P02AtanPositive.lo = N3.frac (356713444324444538331723462261072257727764944718443339464033047980233507750225553684620934092640461905445628071944557641859446471165743428354947617450647827182317039663563989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d4d5c53ea38b320
  have hBridge46 : q11EdgeS004G023082P02AtanPositive.hi = N3.frac (1783567221623712745941519571470040813317110280579141360772839063861773997992748126523878043229957221774634844392190201625536034567588335713765846738729118901940542473211684823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5bdf2fc0c67de77
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (356713444324444538331723462261072257727764944718443339464033047980233507750225553684620934092640461905445628071944557641859446471165743428354947617450647827182317039663563989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (356713444324444538331723462261072257727764944718443339464033047980233507750225553684620934092640461905445628071944557641859446471165743428354947617450647827182317039663563989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P02AtanShifted.hi) = q11EdgeS004G023082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1783567221623712745941519571470040813317110280579141360772839063861773997992748126523878043229957221774634844392190201625536034567588335713765846738729118901940542473211684823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1783567221623712745941519571470040813317110280579141360772839063861773997992748126523878043229957221774634844392190201625536034567588335713765846738729118901940542473211684823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P02AtanShifted.lo) = q11EdgeS004G023082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082P02AtanValue_exact : atanI q11EdgeS004G023082P02AtanArgument = q11EdgeS004G023082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082P02AtanArgument q11EdgeS004G023082P02AtanMagnitude q11EdgeS004G023082P02AtanPositive q11EdgeS004G023082P02AtanValue
    q11EdgeS004G023082P02AtanMagnitude_exact q11EdgeS004G023082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P02AtanArgument = N3.frac (561490173199404221501) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (0 : Int) * 293852636837500000000 ≤ (561490173199404221501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561490173199404221501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P02AtanPositive.lo = N3.frac (356713444324444538331723462261072257727764944718443339464033047980233507750225553684620934092640461905445628071944557641859446471165743428354947617450647827182317039663563989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d4d5c53ea38b320
  have hBridge10 : q11EdgeS004G023082P02AtanPositive.hi = N3.frac (1783567221623712745941519571470040813317110280579141360772839063861773997992748126523878043229957221774634844392190201625536034567588335713765846738729118901940542473211684823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5bdf2fc0c67de77
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1196981381056 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (356713444324444538331723462261072257727764944718443339464033047980233507750225553684620934092640461905445628071944557641859446471165743428354947617450647827182317039663563989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 169709262478418402096665100189428343745824483088055747947848890666980179472727513154417186014004985715515454776888650385066068671539270643785012189515242203786796942925758464 rfl
  have hInt13 : (356713444324444538331723462261072257727764944718443339464033047980233507750225553684620934092640461905445628071944557641859446471165743428354947617450647827182317039663563989 : Int) * 1099511627776 < ((1196981381056 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 157957137371985399091655188463014331391061385720855037479428575279442813547380409789398150227818020415288302304280112722956578708703857200853173422181295396213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G023082P02AtanPositive.lo) = N3.frac (1196981381056) 1099511627776 := root129_rdn_cert (1196981381056 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1196981381058 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1783567221623712745941519571470040813317110280579141360772839063861773997992748126523878043229957221774634844392190201625536034567588335713765846738729118901940542473211684823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 848546323208537483717950058084643826689039732526097335115736424496584355464456886305331591251093483356867367443665887769544371771305228778854959237254363889444454360204443647 rfl
  have hInt17 : (1783567221623712745941519571470040813317110280579141360772839063861773997992748126523878043229957221774634844392190201625536034567588335713765846738729118901940542473211684823 : Int) * 1099511627776 ≤ (1196981381058 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 789785676043481522223651385177569548995389611518456592020650905235530609636082728413745089958021547297151417962177927770568865129910410444335968821228324110555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G023082P02AtanPositive.hi) = N3.frac (1196981381058) 1099511627776 := root129_rup_cert (1196981381058 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082P02AtanValue.lo = N3.frac (18702834079) (17179869184) := rfl
  have hBridge20 : q11EdgeS004G023082P02AtanValue.hi = N3.frac (598490690529) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196981381056 : Int) * 17179869184 = (18702834079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082P02AtanPositive.lo) = q11EdgeS004G023082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1196981381058 : Int) * 549755813888 = (598490690529 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082P02AtanPositive.hi) = q11EdgeS004G023082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082P02 : EV := ⟨⟨((204466025361 : Rat) / 1099511627776), ((51116506349 : Rat) / 274877906944)⟩, ⟨((1212124633135 : Rat) / 2199023255552), ((1212124633177 : Rat) / 2199023255552)⟩, ⟨((18702834079 : Rat) / 17179869184), ((598490690529 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G023082P02AtU_exact : edge q11EdgeS004G023082P02U q11EdgeS004G023082Y = q11EdgeS004G023082P02 := by
  refine q11Edge082_exact q11EdgeS004G023082P02U q11EdgeS004G023082Y q11EdgeS004G023082P02LogArgument q11EdgeS004G023082P02AtanArgument q11EdgeS004G023082P02LogValue q11EdgeS004G023082P02AtanValue q11EdgeS004G023082P02
    q11EdgeS004G023082P02LogArgument_exact q11EdgeS004G023082P02AtanArgument_exact q11EdgeS004G023082P02LogValue_exact q11EdgeS004G023082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P02U = N3.frac (561490173199404221501) (365191213166096245000) := rfl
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
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (561490173199404221501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561490173199404221501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082P02LogValue.lo = N3.frac (1212124633135) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G023082P02LogValue.hi = N3.frac (1212124633177) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1212124633135 : Int) * (2199023255552 : Int) = (1212124633135 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.lo) = N3.frac (1212124633135) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1212124633177 : Int) * (2199023255552 : Int) = (1212124633177 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.hi) = N3.frac (1212124633177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082P02AtanValue.lo = N3.frac (18702834079) (17179869184) := rfl
  have hBridge37 : q11EdgeS004G023082P02AtanValue.hi = N3.frac (598490690529) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1212124633135 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-986898622417 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.lo) - (1 : Rat)) = N3.frac (-986898622417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (561490173199404221501 : Int) * (-986898622417 : Int) * (803063970475493369990862602240000 : Int) = (-554133878431174759644471231987917 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.lo) - (1 : Rat))) = N3.frac (-554133878431174759644471231987917) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (39212107933373699706585088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (18702834079 : Int) * (39212107933373699706585088 : Int) = (34349231940302536157265625 : Int) * 73038242633219249 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082P02AtanValue.lo) = N3.frac (34349231940302536157265625) (39212107933373699706585088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (39212107933373699706585088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-554133878431174759644471231987917 : Int) * 39212107933373699706585088 + (34349231940302536157265625 : Int) * 803063970475493369990862602240000) * (803063970475493369990862602240000 : Int) = (149338391706221180856328768012083 : Int) * 803063970475493369990862602240000 * 39212107933373699706585088 := rfl
  have hBridge57 : ((q11EdgeS004G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P02AtanValue.lo)) = N3.frac (149338391706221180856328768012083) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1212124633177 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-986898622375 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.hi) - (1 : Rat)) = N3.frac (-986898622375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6424511763803946959926900817920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (561490173199404221501 : Int) * (-986898622375 : Int) * (6424511763803946959926900817920 : Int) = (-4433071027260737378960770037479 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.hi) - (1 : Rat))) = N3.frac (-4433071027260737378960770037479) (6424511763803946959926900817920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (598490690529 : Int) * (1254787453867958390610722816 : Int) = (1099175422091517736012734375 : Int) * 73038242633219249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082P02AtanValue.hi) = N3.frac (1099175422091517736012734375) (1254787453867958390610722816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6424511763803946959926900817920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6424511763803946959926900817920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4433071027260737378960770037479 : Int) * 1254787453867958390610722816 + (1099175422091517736012734375 : Int) * 6424511763803946959926900817920) * (6424511763803946959926900817920 : Int) = (1194707133847833429424429962521 : Int) * 6424511763803946959926900817920 * 1254787453867958390610722816 := rfl
  have hBridge77 : ((q11EdgeS004G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P02AtanValue.hi)) = N3.frac (1194707133847833429424429962521) (6424511763803946959926900817920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (803063970475493369990862602240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (204466025361 : Int) * 803063970475493369990862602240000 ≤ (149338391706221180856328768012083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 609565931691864140511763557777408 rfl
  have hInt80 : (149338391706221180856328768012083 : Int) * 1099511627776 < ((204466025361 : Int)+1) * 803063970475493369990862602240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193498038783629229479099044462591 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P02AtanValue.lo))) = N3.frac (204466025361) 1099511627776 := root129_rdn_cert (204466025361 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6424511763803946959926900817920 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((204466025396 : Int)-1) * 6424511763803946959926900817920 < (1194707133847833429424429962521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4216779367716652891894391504895 rfl
  have hInt84 : (1194707133847833429424429962521 : Int) * 1099511627776 ≤ (204466025396 : Int) * 6424511763803946959926900817920 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2207732396087294068032509313024 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P02AtanValue.hi))) = N3.frac (204466025396) 1099511627776 := root129_rup_cert (204466025396 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082P02.g.lo = N3.frac (204466025361) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (204466025361 : Int) * 1099511627776 = (204466025361 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P02AtanValue.lo))) = q11EdgeS004G023082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082P02.g.hi = N3.frac (51116506349) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (204466025396 : Int) * 274877906944 = (51116506349 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P02AtanValue.hi))) = q11EdgeS004G023082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082P02.l.lo = N3.frac (1212124633135) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1212124633135 : Int) * 2199023255552 = (1212124633135 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.lo) = q11EdgeS004G023082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082P02.l.hi = N3.frac (1212124633177) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1212124633177 : Int) * 2199023255552 = (1212124633177 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P02LogValue.hi) = q11EdgeS004G023082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082P02.a.lo = N3.frac (18702834079) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (18702834079 : Int) * 17179869184 = (18702834079 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS004G023082P02AtanValue.lo = q11EdgeS004G023082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082P02.a.hi = N3.frac (598490690529) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (598490690529 : Int) * 549755813888 = (598490690529 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G023082P02AtanValue.hi = q11EdgeS004G023082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082P02_exact : edge (q11EdgeS004G023082X - pinnedEdge 2) q11EdgeS004G023082Y = q11EdgeS004G023082P02 := by
  rw [q11EdgeS004G023082P02U_exact]
  exact q11EdgeS004G023082P02AtU_exact

end Li2Lean.P0.Q11Data
end
