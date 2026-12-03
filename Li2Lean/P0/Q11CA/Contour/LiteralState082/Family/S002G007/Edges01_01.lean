/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G007.Coordinates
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
def q11EdgeS002G007082P01U : Rat := ((1268142119684457172487 : Rat) / 627823458331193502500)
def q11EdgeS002G007082P01LogArgument : Rat := ((1617438496864420503670963230874898869765169 : Rat) / 394162294830939864123052426098217506250000)
def q11EdgeS002G007082P01AtanArgument : Rat := ((1268142119684457172487 : Rat) / 96198030887500000000)
theorem q11EdgeS002G007082P01U_exact : q11EdgeS002G007082X - pinnedEdge 1 = q11EdgeS002G007082P01U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 32 - (12 : Int) * 1255646916662387005000) * (627823458331193502500 : Int) = (1268142119684457172487 : Int) * 1255646916662387005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G007082X - pinnedEdge 1) = N3.frac (1268142119684457172487) (627823458331193502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082P01U = N3.frac (1268142119684457172487) (627823458331193502500) := rfl
  have hInt9 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1268142119684457172487 : Int) * 627823458331193502500 = (1268142119684457172487 : Int) * 627823458331193502500 := rfl
  have hBridge12 : (q11EdgeS002G007082X - pinnedEdge 1) = q11EdgeS002G007082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082P01LogArgument_exact : q11EdgeS002G007082P01U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082P01LogArgument := by
  have hBridge1 : q11EdgeS002G007082P01U = N3.frac (1268142119684457172487) (627823458331193502500) := rfl
  have hInt2 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268142119684457172487 : Int) * (1268142119684457172487 : Int) * (394162294830939864123052426098217506250000 : Int) = (1608184435717788099633306980874898869765169 : Int) * 627823458331193502500 * 627823458331193502500 := rfl
  have hBridge6 : (q11EdgeS002G007082P01U * q11EdgeS002G007082P01U) = N3.frac (1608184435717788099633306980874898869765169) (394162294830939864123052426098217506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01U ^ 2) = (q11EdgeS002G007082P01U * q11EdgeS002G007082P01U) := pow_two q11EdgeS002G007082P01U
  have hBridge8 : (q11EdgeS002G007082P01U ^ 2) = N3.frac (1608184435717788099633306980874898869765169) (394162294830939864123052426098217506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1608184435717788099633306980874898869765169 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 394162294830939864123052426098217506250000) * (394162294830939864123052426098217506250000 : Int) = (1617438496864420503670963230874898869765169 : Int) * 394162294830939864123052426098217506250000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082P01U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (1617438496864420503670963230874898869765169) (394162294830939864123052426098217506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082P01LogArgument = N3.frac (1617438496864420503670963230874898869765169) (394162294830939864123052426098217506250000) := rfl
  have hInt23 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1617438496864420503670963230874898869765169 : Int) * 394162294830939864123052426098217506250000 = (1617438496864420503670963230874898869765169 : Int) * 394162294830939864123052426098217506250000 := rfl
  have hBridge26 : ((q11EdgeS002G007082P01U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082P01AtanArgument_exact : q11EdgeS002G007082P01U / q11EdgeS002G007082Y = q11EdgeS002G007082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G007082P01U = N3.frac (1268142119684457172487) (627823458331193502500) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1268142119684457172487 : Int) * 251129383332477401 * (96198030887500000000 : Int) = (1268142119684457172487 : Int) * 627823458331193502500 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082P01U / q11EdgeS002G007082Y) = N3.frac (1268142119684457172487) (96198030887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082P01AtanArgument = N3.frac (1268142119684457172487) (96198030887500000000) := rfl
  have hInt10 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1268142119684457172487 : Int) * 96198030887500000000 = (1268142119684457172487 : Int) * 96198030887500000000 := rfl
  have hBridge13 : (q11EdgeS002G007082P01U / q11EdgeS002G007082Y) = q11EdgeS002G007082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082P01LogK : Int := 2
def q11EdgeS002G007082P01LogDown : Rat := ((1127956972189 : Rat) / 1099511627776)
def q11EdgeS002G007082P01LogUp : Rat := ((563978486095 : Rat) / 549755813888)
def q11EdgeS002G007082P01LogY : Rat := ((28445344413 : Rat) / 2227468599965)
theorem q11EdgeS002G007082P01LogK_exact : logRed q11EdgeS002G007082P01LogArgument = q11EdgeS002G007082P01LogK := by
  have hBridge1 : q11EdgeS002G007082P01LogArgument = N3.frac (1617438496864420503670963230874898869765169) (394162294830939864123052426098217506250000) := rfl
  have hInt2 : (394162294830939864123052426098217506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (128150374945613197516539191822532192282929 : Int) * 1617438496864420503670963230874898869765169 + (-525862956814646531771257800851976922188678 : Int) * 394162294830939864123052426098217506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082P01LogArgument.num = (1617438496864420503670963230874898869765169 : Int) ∧ q11EdgeS002G007082P01LogArgument.den = (394162294830939864123052426098217506250000 : Nat) := N3.canonical hInt2 (128150374945613197516539191822532192282929) (-525862956814646531771257800851976922188678) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1617438496864420503670963230874898869765169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1617438496864420503670963230874898869765169 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1617438496864420503670963230874898869765169 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 394162294830939864123052426098217506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (394162294830939864123052426098217506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 394162294830939864123052426098217506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1617438496864420503670963230874898869765169 : Int) * 1 * (1576649179323759456492209704392870025000000 : Int) = (1617438496864420503670963230874898869765169 : Int) * 394162294830939864123052426098217506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082P01LogArgument / pow2z (2 : Int)) = N3.frac (1617438496864420503670963230874898869765169) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1617438496864420503670963230874898869765169 : Int) * 3 ≤ (4 : Int) * 1576649179323759456492209704392870025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1454281226701776314955949124946783490704493 rfl
  have hBridge42 : (q11EdgeS002G007082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt45 : (2 : Int) * 1576649179323759456492209704392870025000000 ≤ (1617438496864420503670963230874898869765169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1699017131945742598028470283838956559295507 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G007082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G007082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1617438496864420503670963230874898869765169 : Int) - (Nat.log2 394162294830939864123052426098217506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G007082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G007082P01LogDown_exact : rdn (q11EdgeS002G007082P01LogArgument / pow2z q11EdgeS002G007082P01LogK) = q11EdgeS002G007082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P01LogArgument = N3.frac (1617438496864420503670963230874898869765169) (394162294830939864123052426098217506250000) := rfl
  have hInt10 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1617438496864420503670963230874898869765169 : Int) * 1 * (1576649179323759456492209704392870025000000 : Int) = (1617438496864420503670963230874898869765169 : Int) * 394162294830939864123052426098217506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P01LogArgument / pow2z q11EdgeS002G007082P01LogK) = N3.frac (1617438496864420503670963230874898869765169) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1576649179323759456492209704392870025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1127956972189 : Int) * 1576649179323759456492209704392870025000000 ≤ (1617438496864420503670963230874898869765169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666240876701428452079750996066863332734144 rfl
  have hInt18 : (1617438496864420503670963230874898869765169 : Int) * 1099511627776 < ((1127956972189 : Int)+1) * 1576649179323759456492209704392870025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910408302622331004412458708326006692265855 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082P01LogArgument / pow2z q11EdgeS002G007082P01LogK)) = N3.frac (1127956972189) 1099511627776 := root129_rdn_cert (1127956972189 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P01LogDown = N3.frac (1127956972189) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127956972189 : Int) * 1099511627776 = (1127956972189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082P01LogArgument / pow2z q11EdgeS002G007082P01LogK)) = q11EdgeS002G007082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P01LogUp_exact : rup (q11EdgeS002G007082P01LogArgument / pow2z q11EdgeS002G007082P01LogK) = q11EdgeS002G007082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P01LogArgument = N3.frac (1617438496864420503670963230874898869765169) (394162294830939864123052426098217506250000) := rfl
  have hInt10 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1617438496864420503670963230874898869765169 : Int) * 1 * (1576649179323759456492209704392870025000000 : Int) = (1617438496864420503670963230874898869765169 : Int) * 394162294830939864123052426098217506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P01LogArgument / pow2z q11EdgeS002G007082P01LogK) = N3.frac (1617438496864420503670963230874898869765169) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1576649179323759456492209704392870025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1127956972190 : Int)-1) * 1576649179323759456492209704392870025000000 < (1617438496864420503670963230874898869765169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666240876701428452079750996066863332734143 rfl
  have hInt18 : (1617438496864420503670963230874898869765169 : Int) * 1099511627776 ≤ (1127956972190 : Int) * 1576649179323759456492209704392870025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 910408302622331004412458708326006692265856 rfl
  have hBridge19 : (rup (q11EdgeS002G007082P01LogArgument / pow2z q11EdgeS002G007082P01LogK)) = N3.frac (1127956972190) 1099511627776 := root129_rup_cert (1127956972190 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P01LogUp = N3.frac (563978486095) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127956972190 : Int) * 549755813888 = (563978486095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082P01LogArgument / pow2z q11EdgeS002G007082P01LogK)) = q11EdgeS002G007082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P01LogY_exact : logCoordinate q11EdgeS002G007082P01LogDown = q11EdgeS002G007082P01LogY := by
  have hBridge1 : q11EdgeS002G007082P01LogDown = N3.frac (1127956972189) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1127956972189 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (28445344413 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082P01LogDown - (1 : Rat)) = N3.frac (28445344413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1127956972189 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2227468599965 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082P01LogDown + (1 : Rat)) = N3.frac (2227468599965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28445344413 : Int) * 1099511627776 * (2227468599965 : Int) = (28445344413 : Int) * 1099511627776 * (2227468599965 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082P01LogDown - (1 : Rat)) / (q11EdgeS002G007082P01LogDown + (1 : Rat))) = N3.frac (28445344413) (2227468599965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082P01LogDown = ((q11EdgeS002G007082P01LogDown - (1 : Rat)) / (q11EdgeS002G007082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082P01LogDown = N3.frac (28445344413) (2227468599965) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt23 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28445344413 : Int) * 2227468599965 = (28445344413 : Int) * 2227468599965 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082P01LogDown = q11EdgeS002G007082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082P01LogH0 : Rat := ((33077463674540862435900291736164781066308677030236349849078015768169771454599080089490362125080637835021345879237793522041124 : Rat) / 33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875)
def q11EdgeS002G007082P01LogH1 : Rat := ((6666960893304264408522312256938103976329461568609473935209411971732862207209106679004087346753657163 : Rat) / 19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625)
def q11EdgeS002G007082P01LogH2 : Rat := ((268746499981368318211815034460381970642933882138148199684692979829398442784 : Rat) / 1343575973183297869055996434111703267192567843770812042119757518228970921875)
def q11EdgeS002G007082P01LogH3 : Rat := ((38689765476694421727831157944704595045762672771361 : Rat) / 270794006360086000623612654039705822746486116506875)
def q11EdgeS002G007082P01LogH4 : Rat := ((54585062240699376890844596 : Rat) / 491200020019173682602121275)
def q11EdgeS002G007082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P01LogP1 : Rat := ((809137618774190314569 : Rat) / 4961616363830037198001225)
def q11EdgeS002G007082P01LogP2 : Rat := ((654703686115566938617433356456447173655761 : Rat) / 24617636941826000056692059458155074795135101500625)
def q11EdgeS002G007082P01LogP3 : Rat := ((529745381586234758135756845212921631017065152037982578309082009 : Rat) / 122143270289390715368726948555609387926597076706437458374523410748088265625)
def q11EdgeS002G007082P01LogP4 : Rat := ((428636916613310797398494441964181335344109853771467286401962628266164438657328489121 : Rat) / 606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625)
def q11EdgeS002G007082P01LogP5 : Rat := ((346826254027205475009443697927641565871639919651588242036832681056532027247861749754103300767752484303849 : Rat) / 3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625)
def q11EdgeS002G007082P01LogP6 : Rat := ((280630169311945471951809911027843717711464255623042144149451249797593250499622129236592597883908809183106283126010092287476081 : Rat) / 14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625)
theorem q11EdgeS002G007082P01LogH6_exact : hsum (q11EdgeS002G007082P01LogY ^ 2) 6 0 = q11EdgeS002G007082P01LogH6 := by
  have hBridge1 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt2 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge6 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge8 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082P01LogH5_exact : hsum (q11EdgeS002G007082P01LogY ^ 2) 5 1 = q11EdgeS002G007082P01LogH5 := by
  have hBridge1 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt2 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge6 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge8 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (809137618774190314569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4961616363830037198001225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH6)) = q11EdgeS002G007082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 5 0 q11EdgeS002G007082P01LogH6 q11EdgeS002G007082P01LogH5 q11EdgeS002G007082P01LogH6_exact hBridge32
theorem q11EdgeS002G007082P01LogH4_exact : hsum (q11EdgeS002G007082P01LogY ^ 2) 4 2 = q11EdgeS002G007082P01LogH4 := by
  have hBridge1 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt2 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge6 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge8 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P01LogH4 = N3.frac (54585062240699376890844596) (491200020019173682602121275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54577780002130409178013475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (809137618774190314569 : Int) * (1 : Int) * (54577780002130409178013475 : Int) = (809137618774190314569 : Int) * 4961616363830037198001225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH5) = N3.frac (809137618774190314569) (54577780002130409178013475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54577780002130409178013475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491200020019173682602121275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54577780002130409178013475 + (809137618774190314569 : Int) * 9) * (491200020019173682602121275 : Int) = (54585062240699376890844596 : Int) * 9 * 54577780002130409178013475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH5)) = N3.frac (54585062240699376890844596) (491200020019173682602121275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491200020019173682602121275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491200020019173682602121275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54585062240699376890844596 : Int) * 491200020019173682602121275 = (54585062240699376890844596 : Int) * 491200020019173682602121275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH5)) = q11EdgeS002G007082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 4 1 q11EdgeS002G007082P01LogH5 q11EdgeS002G007082P01LogH4 q11EdgeS002G007082P01LogH5_exact hBridge32
theorem q11EdgeS002G007082P01LogH3_exact : hsum (q11EdgeS002G007082P01LogY ^ 2) 3 3 = q11EdgeS002G007082P01LogH3 := by
  have hBridge1 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt2 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge6 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge8 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P01LogH3 = N3.frac (38689765476694421727831157944704595045762672771361) (270794006360086000623612654039705822746486116506875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P01LogH4 = N3.frac (54585062240699376890844596) (491200020019173682602121275) := rfl
  have hInt19 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491200020019173682602121275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (270794006360086000623612654039705822746486116506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (809137618774190314569 : Int) * (54585062240699376890844596 : Int) * (270794006360086000623612654039705822746486116506875 : Int) = (4907425253564495886493081889477510550370413236 : Int) * 4961616363830037198001225 * 491200020019173682602121275 := rfl
  have hBridge23 : ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH4) = N3.frac (4907425253564495886493081889477510550370413236) (270794006360086000623612654039705822746486116506875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (270794006360086000623612654039705822746486116506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (270794006360086000623612654039705822746486116506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 270794006360086000623612654039705822746486116506875 + (4907425253564495886493081889477510550370413236 : Int) * 7) * (270794006360086000623612654039705822746486116506875 : Int) = (38689765476694421727831157944704595045762672771361 : Int) * 7 * 270794006360086000623612654039705822746486116506875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH4)) = N3.frac (38689765476694421727831157944704595045762672771361) (270794006360086000623612654039705822746486116506875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (270794006360086000623612654039705822746486116506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (270794006360086000623612654039705822746486116506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38689765476694421727831157944704595045762672771361 : Int) * 270794006360086000623612654039705822746486116506875 = (38689765476694421727831157944704595045762672771361 : Int) * 270794006360086000623612654039705822746486116506875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH4)) = q11EdgeS002G007082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 3 2 q11EdgeS002G007082P01LogH4 q11EdgeS002G007082P01LogH3 q11EdgeS002G007082P01LogH4_exact hBridge32
theorem q11EdgeS002G007082P01LogH2_exact : hsum (q11EdgeS002G007082P01LogY ^ 2) 2 4 = q11EdgeS002G007082P01LogH2 := by
  have hBridge1 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt2 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge6 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge8 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P01LogH2 = N3.frac (268746499981368318211815034460381970642933882138148199684692979829398442784) (1343575973183297869055996434111703267192567843770812042119757518228970921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P01LogH3 = N3.frac (38689765476694421727831157944704595045762672771361) (270794006360086000623612654039705822746486116506875) := rfl
  have hInt19 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (270794006360086000623612654039705822746486116506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1343575973183297869055996434111703267192567843770812042119757518228970921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (809137618774190314569 : Int) * (38689765476694421727831157944704595045762672771361 : Int) * (1343575973183297869055996434111703267192567843770812042119757518228970921875 : Int) = (31305344708744400615747638041317204420313383985791260741476183604258409 : Int) * 4961616363830037198001225 * 270794006360086000623612654039705822746486116506875 := rfl
  have hBridge23 : ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH3) = N3.frac (31305344708744400615747638041317204420313383985791260741476183604258409) (1343575973183297869055996434111703267192567843770812042119757518228970921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1343575973183297869055996434111703267192567843770812042119757518228970921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1343575973183297869055996434111703267192567843770812042119757518228970921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1343575973183297869055996434111703267192567843770812042119757518228970921875 + (31305344708744400615747638041317204420313383985791260741476183604258409 : Int) * 5) * (1343575973183297869055996434111703267192567843770812042119757518228970921875 : Int) = (268746499981368318211815034460381970642933882138148199684692979829398442784 : Int) * 5 * 1343575973183297869055996434111703267192567843770812042119757518228970921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH3)) = N3.frac (268746499981368318211815034460381970642933882138148199684692979829398442784) (1343575973183297869055996434111703267192567843770812042119757518228970921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1343575973183297869055996434111703267192567843770812042119757518228970921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1343575973183297869055996434111703267192567843770812042119757518228970921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (268746499981368318211815034460381970642933882138148199684692979829398442784 : Int) * 1343575973183297869055996434111703267192567843770812042119757518228970921875 = (268746499981368318211815034460381970642933882138148199684692979829398442784 : Int) * 1343575973183297869055996434111703267192567843770812042119757518228970921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH3)) = q11EdgeS002G007082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 2 3 q11EdgeS002G007082P01LogH3 q11EdgeS002G007082P01LogH2 q11EdgeS002G007082P01LogH3_exact hBridge32
theorem q11EdgeS002G007082P01LogH1_exact : hsum (q11EdgeS002G007082P01LogY ^ 2) 1 5 = q11EdgeS002G007082P01LogH1 := by
  have hBridge1 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt2 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge6 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge8 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P01LogH1 = N3.frac (6666960893304264408522312256938103976329461568609473935209411971732862207209106679004087346753657163) (19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P01LogH2 = N3.frac (268746499981368318211815034460381970642933882138148199684692979829398442784) (1343575973183297869055996434111703267192567843770812042119757518228970921875) := rfl
  have hInt19 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1343575973183297869055996434111703267192567843770812042119757518228970921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6666308534595117941494096854956038025460869080180639825949571585271493662248000290001432395629296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (809137618774190314569 : Int) * (268746499981368318211815034460381970642933882138148199684692979829398442784 : Int) * (6666308534595117941494096854956038025460869080180639825949571585271493662248000290001432395629296875 : Int) = (217452903048822342738467327355316956197496142944703086613462153789514987035463000884983708120096 : Int) * 4961616363830037198001225 * 1343575973183297869055996434111703267192567843770812042119757518228970921875 := rfl
  have hBridge23 : ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH2) = N3.frac (217452903048822342738467327355316956197496142944703086613462153789514987035463000884983708120096) (6666308534595117941494096854956038025460869080180639825949571585271493662248000290001432395629296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6666308534595117941494096854956038025460869080180639825949571585271493662248000290001432395629296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6666308534595117941494096854956038025460869080180639825949571585271493662248000290001432395629296875 + (217452903048822342738467327355316956197496142944703086613462153789514987035463000884983708120096 : Int) * 3) * (19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625 : Int) = (6666960893304264408522312256938103976329461568609473935209411971732862207209106679004087346753657163 : Int) * 3 * 6666308534595117941494096854956038025460869080180639825949571585271493662248000290001432395629296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH2)) = N3.frac (6666960893304264408522312256938103976329461568609473935209411971732862207209106679004087346753657163) (19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6666960893304264408522312256938103976329461568609473935209411971732862207209106679004087346753657163 : Int) * 19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625 = (6666960893304264408522312256938103976329461568609473935209411971732862207209106679004087346753657163 : Int) * 19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH2)) = q11EdgeS002G007082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 1 4 q11EdgeS002G007082P01LogH2 q11EdgeS002G007082P01LogH1 q11EdgeS002G007082P01LogH2_exact hBridge32
theorem q11EdgeS002G007082P01LogH0_exact : hsum (q11EdgeS002G007082P01LogY ^ 2) 0 6 = q11EdgeS002G007082P01LogH0 := by
  have hBridge1 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt2 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge6 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge8 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P01LogH0 = N3.frac (33077463674540862435900291736164781066308677030236349849078015768169771454599080089490362125080637835021345879237793522041124) (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P01LogH1 = N3.frac (6666960893304264408522312256938103976329461568609473935209411971732862207209106679004087346753657163) (19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625) := rfl
  have hInt19 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (809137618774190314569 : Int) * (6666960893304264408522312256938103976329461568609473935209411971732862207209106679004087346753657163 : Int) * (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 : Int) = (1798162953889620401320124115898047025165901329014716297984198245267330812649592711463735935798615826759474717991383369249 : Int) * 4961616363830037198001225 * 19998925603785353824482290564868114076382607240541919477848714755814480986744000870004297186887890625 := rfl
  have hBridge23 : ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH1) = N3.frac (1798162953889620401320124115898047025165901329014716297984198245267330812649592711463735935798615826759474717991383369249) (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 + (1798162953889620401320124115898047025165901329014716297984198245267330812649592711463735935798615826759474717991383369249 : Int) * 1) * (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 : Int) = (33077463674540862435900291736164781066308677030236349849078015768169771454599080089490362125080637835021345879237793522041124 : Int) * 1 * 33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH1)) = N3.frac (33077463674540862435900291736164781066308677030236349849078015768169771454599080089490362125080637835021345879237793522041124) (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33077463674540862435900291736164781066308677030236349849078015768169771454599080089490362125080637835021345879237793522041124 : Int) * 33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 = (33077463674540862435900291736164781066308677030236349849078015768169771454599080089490362125080637835021345879237793522041124 : Int) * 33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P01LogY ^ 2) * q11EdgeS002G007082P01LogH1)) = q11EdgeS002G007082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 0 5 q11EdgeS002G007082P01LogH1 q11EdgeS002G007082P01LogH0 q11EdgeS002G007082P01LogH1_exact hBridge32
theorem q11EdgeS002G007082P01LogP0_exact : (q11EdgeS002G007082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P01LogP0 := by
  have hBridge1 : q11EdgeS002G007082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082P01LogP1_exact : (q11EdgeS002G007082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P01LogP1 := by
  have hBridge1 : q11EdgeS002G007082P01LogP1 = N3.frac (809137618774190314569) (4961616363830037198001225) := rfl
  have hBridge2 : q11EdgeS002G007082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt4 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge8 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge10 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (809137618774190314569 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 1 * 4961616363830037198001225 := rfl
  have hBridge15 : (q11EdgeS002G007082P01LogP0 * (q11EdgeS002G007082P01LogY ^ 2)) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (809137618774190314569 : Int) * 4961616363830037198001225 = (809137618774190314569 : Int) * 4961616363830037198001225 := rfl
  have hBridge19 : (q11EdgeS002G007082P01LogP0 * (q11EdgeS002G007082P01LogY ^ 2)) = q11EdgeS002G007082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 0 q11EdgeS002G007082P01LogP0 q11EdgeS002G007082P01LogP1 q11EdgeS002G007082P01LogP0_exact hBridge19
theorem q11EdgeS002G007082P01LogP2_exact : (q11EdgeS002G007082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P01LogP2 := by
  have hBridge1 : q11EdgeS002G007082P01LogP2 = N3.frac (654703686115566938617433356456447173655761) (24617636941826000056692059458155074795135101500625) := rfl
  have hBridge2 : q11EdgeS002G007082P01LogP1 = N3.frac (809137618774190314569) (4961616363830037198001225) := rfl
  have hBridge3 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt4 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge8 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge10 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge9.trans hBridge8
  have hInt11 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24617636941826000056692059458155074795135101500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (809137618774190314569 : Int) * (809137618774190314569 : Int) * (24617636941826000056692059458155074795135101500625 : Int) = (654703686115566938617433356456447173655761 : Int) * 4961616363830037198001225 * 4961616363830037198001225 := rfl
  have hBridge15 : (q11EdgeS002G007082P01LogP1 * (q11EdgeS002G007082P01LogY ^ 2)) = N3.frac (654703686115566938617433356456447173655761) (24617636941826000056692059458155074795135101500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24617636941826000056692059458155074795135101500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24617636941826000056692059458155074795135101500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (654703686115566938617433356456447173655761 : Int) * 24617636941826000056692059458155074795135101500625 = (654703686115566938617433356456447173655761 : Int) * 24617636941826000056692059458155074795135101500625 := rfl
  have hBridge19 : (q11EdgeS002G007082P01LogP1 * (q11EdgeS002G007082P01LogY ^ 2)) = q11EdgeS002G007082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 1 q11EdgeS002G007082P01LogP1 q11EdgeS002G007082P01LogP2 q11EdgeS002G007082P01LogP1_exact hBridge19
theorem q11EdgeS002G007082P01LogP3_exact : (q11EdgeS002G007082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P01LogP3 := by
  have hBridge1 : q11EdgeS002G007082P01LogP3 = N3.frac (529745381586234758135756845212921631017065152037982578309082009) (122143270289390715368726948555609387926597076706437458374523410748088265625) := rfl
  have hBridge2 : q11EdgeS002G007082P01LogP2 = N3.frac (654703686115566938617433356456447173655761) (24617636941826000056692059458155074795135101500625) := rfl
  have hBridge3 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt4 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge8 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge10 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge9.trans hBridge8
  have hInt11 : (24617636941826000056692059458155074795135101500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122143270289390715368726948555609387926597076706437458374523410748088265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (654703686115566938617433356456447173655761 : Int) * (809137618774190314569 : Int) * (122143270289390715368726948555609387926597076706437458374523410748088265625 : Int) = (529745381586234758135756845212921631017065152037982578309082009 : Int) * 24617636941826000056692059458155074795135101500625 * 4961616363830037198001225 := rfl
  have hBridge15 : (q11EdgeS002G007082P01LogP2 * (q11EdgeS002G007082P01LogY ^ 2)) = N3.frac (529745381586234758135756845212921631017065152037982578309082009) (122143270289390715368726948555609387926597076706437458374523410748088265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122143270289390715368726948555609387926597076706437458374523410748088265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122143270289390715368726948555609387926597076706437458374523410748088265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (529745381586234758135756845212921631017065152037982578309082009 : Int) * 122143270289390715368726948555609387926597076706437458374523410748088265625 = (529745381586234758135756845212921631017065152037982578309082009 : Int) * 122143270289390715368726948555609387926597076706437458374523410748088265625 := rfl
  have hBridge19 : (q11EdgeS002G007082P01LogP2 * (q11EdgeS002G007082P01LogY ^ 2)) = q11EdgeS002G007082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 2 q11EdgeS002G007082P01LogP2 q11EdgeS002G007082P01LogP3 q11EdgeS002G007082P01LogP2_exact hBridge19
theorem q11EdgeS002G007082P01LogP4_exact : (q11EdgeS002G007082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P01LogP4 := by
  have hBridge1 : q11EdgeS002G007082P01LogP4 = N3.frac (428636916613310797398494441964181335344109853771467286401962628266164438657328489121) (606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625) := rfl
  have hBridge2 : q11EdgeS002G007082P01LogP3 = N3.frac (529745381586234758135756845212921631017065152037982578309082009) (122143270289390715368726948555609387926597076706437458374523410748088265625) := rfl
  have hBridge3 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt4 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge8 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge10 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge9.trans hBridge8
  have hInt11 : (122143270289390715368726948555609387926597076706437458374523410748088265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (529745381586234758135756845212921631017065152037982578309082009 : Int) * (809137618774190314569 : Int) * (606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625 : Int) = (428636916613310797398494441964181335344109853771467286401962628266164438657328489121 : Int) * 122143270289390715368726948555609387926597076706437458374523410748088265625 * 4961616363830037198001225 := rfl
  have hBridge15 : (q11EdgeS002G007082P01LogP3 * (q11EdgeS002G007082P01LogY ^ 2)) = N3.frac (428636916613310797398494441964181335344109853771467286401962628266164438657328489121) (606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (428636916613310797398494441964181335344109853771467286401962628266164438657328489121 : Int) * 606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625 = (428636916613310797398494441964181335344109853771467286401962628266164438657328489121 : Int) * 606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625 := rfl
  have hBridge19 : (q11EdgeS002G007082P01LogP3 * (q11EdgeS002G007082P01LogY ^ 2)) = q11EdgeS002G007082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 3 q11EdgeS002G007082P01LogP3 q11EdgeS002G007082P01LogP4 q11EdgeS002G007082P01LogP3_exact hBridge19
theorem q11EdgeS002G007082P01LogP5_exact : (q11EdgeS002G007082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P01LogP5 := by
  have hBridge1 : q11EdgeS002G007082P01LogP5 = N3.frac (346826254027205475009443697927641565871639919651588242036832681056532027247861749754103300767752484303849) (3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625) := rfl
  have hBridge2 : q11EdgeS002G007082P01LogP4 = N3.frac (428636916613310797398494441964181335344109853771467286401962628266164438657328489121) (606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625) := rfl
  have hBridge3 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt4 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge8 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge10 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge9.trans hBridge8
  have hInt11 : (606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (428636916613310797398494441964181335344109853771467286401962628266164438657328489121 : Int) * (809137618774190314569 : Int) * (3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625 : Int) = (346826254027205475009443697927641565871639919651588242036832681056532027247861749754103300767752484303849 : Int) * 606028048599556176499463350450548911405533552743694529631779235024681242022545480909221126875390625 * 4961616363830037198001225 := rfl
  have hBridge15 : (q11EdgeS002G007082P01LogP4 * (q11EdgeS002G007082P01LogY ^ 2)) = N3.frac (346826254027205475009443697927641565871639919651588242036832681056532027247861749754103300767752484303849) (3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346826254027205475009443697927641565871639919651588242036832681056532027247861749754103300767752484303849 : Int) * 3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625 = (346826254027205475009443697927641565871639919651588242036832681056532027247861749754103300767752484303849 : Int) * 3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625 := rfl
  have hBridge19 : (q11EdgeS002G007082P01LogP4 * (q11EdgeS002G007082P01LogY ^ 2)) = q11EdgeS002G007082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 4 q11EdgeS002G007082P01LogP4 q11EdgeS002G007082P01LogP5 q11EdgeS002G007082P01LogP4_exact hBridge19
theorem q11EdgeS002G007082P01LogP6_exact : (q11EdgeS002G007082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P01LogP6 := by
  have hBridge1 : q11EdgeS002G007082P01LogP6 = N3.frac (280630169311945471951809911027843717711464255623042144149451249797593250499622129236592597883908809183106283126010092287476081) (14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625) := rfl
  have hBridge2 : q11EdgeS002G007082P01LogP5 = N3.frac (346826254027205475009443697927641565871639919651588242036832681056532027247861749754103300767752484303849) (3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625) := rfl
  have hBridge3 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hInt4 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge8 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge10 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge9.trans hBridge8
  have hInt11 : (3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346826254027205475009443697927641565871639919651588242036832681056532027247861749754103300767752484303849 : Int) * (809137618774190314569 : Int) * (14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625 : Int) = (280630169311945471951809911027843717711464255623042144149451249797593250499622129236592597883908809183106283126010092287476081 : Int) * 3006878682871542983227179237458989365389410102627939557525457415447682193071493681525354399013167201744962400410891103515625 * 4961616363830037198001225 := rfl
  have hBridge15 : (q11EdgeS002G007082P01LogP5 * (q11EdgeS002G007082P01LogY ^ 2)) = N3.frac (280630169311945471951809911027843717711464255623042144149451249797593250499622129236592597883908809183106283126010092287476081) (14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (280630169311945471951809911027843717711464255623042144149451249797593250499622129236592597883908809183106283126010092287476081 : Int) * 14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625 = (280630169311945471951809911027843717711464255623042144149451249797593250499622129236592597883908809183106283126010092287476081 : Int) * 14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625 := rfl
  have hBridge19 : (q11EdgeS002G007082P01LogP5 * (q11EdgeS002G007082P01LogY ^ 2)) = q11EdgeS002G007082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01LogY ^ 2) 5 q11EdgeS002G007082P01LogP5 q11EdgeS002G007082P01LogP6 q11EdgeS002G007082P01LogP5_exact hBridge19
def q11EdgeS002G007082P01LogPositive : QI := ⟨((776165193169 : Rat) / 549755813888), ((388082596585 : Rat) / 274877906944)⟩
theorem q11EdgeS002G007082P01LogPositive_exact : logPos q11EdgeS002G007082P01LogArgument q11EdgeS002G007082P01LogK = q11EdgeS002G007082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082P01LogArgument q11EdgeS002G007082P01LogK q11EdgeS002G007082P01LogDown q11EdgeS002G007082P01LogUp q11EdgeS002G007082P01LogY q11EdgeS002G007082P01LogH0 q11EdgeS002G007082P01LogP6 q11EdgeS002G007082P01LogPositive
    q11EdgeS002G007082P01LogDown_exact q11EdgeS002G007082P01LogUp_exact q11EdgeS002G007082P01LogY_exact q11EdgeS002G007082P01LogH0_exact q11EdgeS002G007082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P01LogDown = N3.frac (1127956972189) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082P01LogUp = N3.frac (563978486095) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G007082P01LogY = N3.frac (28445344413) (2227468599965) := rfl
  have hBridge7 : q11EdgeS002G007082P01LogH0 = N3.frac (33077463674540862435900291736164781066308677030236349849078015768169771454599080089490362125080637835021345879237793522041124) (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875) := rfl
  have hBridge8 : q11EdgeS002G007082P01LogP6 = N3.frac (280630169311945471951809911027843717711464255623042144149451249797593250499622129236592597883908809183106283126010092287476081) (14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1127956972189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1127956972188 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2227468599965 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2227468599964 rfl
  have hInt15 : (0 : Int) * 2227468599965 ≤ (28445344413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28445344413 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G007082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28445344413 : Int) * (33077463674540862435900291736164781066308677030236349849078015768169771454599080089490362125080637835021345879237793522041124 : Int) * (73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375 : Int) = (940899846530811371631237934162384925151891708695454986248984729032233911681566825978524212292009328614900856741717342660640078929640212 : Int) * 2227468599965 * 33075665511586972815498971612048883019283511128907335132780031569924504123786430496778898389144839219194586404519802138671875 := rfl
  have hBridge21 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogH0) = N3.frac (940899846530811371631237934162384925151891708695454986248984729032233911681566825978524212292009328614900856741717342660640078929640212) (73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (940899846530811371631237934162384925151891708695454986248984729032233911681566825978524212292009328614900856741717342660640078929640212 : Int) * (73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375 : Int) = (1881799693061622743262475868324769850303783417390909972497969458064467823363133651957048424584018657229801713483434685321280157859280424 : Int) * 1 * 73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogH0)) = N3.frac (1881799693061622743262475868324769850303783417390909972497969458064467823363133651957048424584018657229801713483434685321280157859280424) (73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33231556101042549792898216303030375948618996371048517490606954586868269853027018033121041785960439775837384866682993754857999741993512683795866603209952392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28445344413 : Int) * (280630169311945471951809911027843717711464255623042144149451249797593250499622129236592597883908809183106283126010092287476081 : Int) * (33231556101042549792898216303030375948618996371048517490606954586868269853027018033121041785960439775837384866682993754857999741993512683795866603209952392578125 : Int) = (7982621818756792184745064257893901383040948909736105689145133745445836548945935792491273209374201067898155404703647353631172130544485453 : Int) * 2227468599965 * 14918978476987156649298116609031350668617772499441805612024078715762418652311733007572790225292283551706459427079115653888799505357615665820556640625 := rfl
  have hBridge31 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) = N3.frac (7982621818756792184745064257893901383040948909736105689145133745445836548945935792491273209374201067898155404703647353631172130544485453) (33231556101042549792898216303030375948618996371048517490606954586868269853027018033121041785960439775837384866682993754857999741993512683795866603209952392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2227468599965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (28445344413 : Int) * (28445344413 : Int) * (4961616363830037198001225 : Int) = (809137618774190314569 : Int) * 2227468599965 * 2227468599965 := rfl
  have hBridge36 : (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) = N3.frac (809137618774190314569) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G007082P01LogY ^ 2) = (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogY) := pow_two q11EdgeS002G007082P01LogY
  have hBridge38 : (q11EdgeS002G007082P01LogY ^ 2) = N3.frac (809137618774190314569) (4961616363830037198001225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4961616363830037198001225 - (809137618774190314569 : Int) * 1) * (4961616363830037198001225 : Int) = (4960807226211263007686656 : Int) * 1 * 4961616363830037198001225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2)) = N3.frac (4960807226211263007686656) (4961616363830037198001225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33231556101042549792898216303030375948618996371048517490606954586868269853027018033121041785960439775837384866682993754857999741993512683795866603209952392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4961616363830037198001225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33226136717478802827929693779052929468961710093908094765729838959090128414568920908600258724677817696345272520595992420315560509205870014290775664230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4960807226211263007686656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7982621818756792184745064257893901383040948909736105689145133745445836548945935792491273209374201067898155404703647353631172130544485453 : Int) * 4961616363830037198001225 * (33226136717478802827929693779052929468961710093908094765729838959090128414568920908600258724677817696345272520595992420315560509205870014290775664230400000000000 : Int) = (7982621818756792184745064257893901383040948909736105689145133745445836548945935792491273209374201067898155404703647353631172130544485453 : Int) * 33231556101042549792898216303030375948618996371048517490606954586868269853027018033121041785960439775837384866682993754857999741993512683795866603209952392578125 * (4960807226211263007686656 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) / ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2))) = N3.frac (7982621818756792184745064257893901383040948909736105689145133745445836548945935792491273209374201067898155404703647353631172130544485453) (33226136717478802827929693779052929468961710093908094765729838959090128414568920908600258724677817696345272520595992420315560509205870014290775664230400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33226136717478802827929693779052929468961710093908094765729838959090128414568920908600258724677817696345272520595992420315560509205870014290775664230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16613068358739401413964846889526464734480855046954047382864919479545064207284460454300129362338908848172636260297996210157780254602935007145387832115200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7982621818756792184745064257893901383040948909736105689145133745445836548945935792491273209374201067898155404703647353631172130544485453 : Int) * (16613068358739401413964846889526464734480855046954047382864919479545064207284460454300129362338908848172636260297996210157780254602935007145387832115200000000000 : Int) = (7982621818756792184745064257893901383040948909736105689145133745445836548945935792491273209374201067898155404703647353631172130544485453 : Int) * 1 * 33226136717478802827929693779052929468961710093908094765729838959090128414568920908600258724677817696345272520595992420315560509205870014290775664230400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) / ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2)))) = N3.frac (7982621818756792184745064257893901383040948909736105689145133745445836548945935792491273209374201067898155404703647353631172130544485453) (16613068358739401413964846889526464734480855046954047382864919479545064207284460454300129362338908848172636260297996210157780254602935007145387832115200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G007082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G007082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G007082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G007082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((563978486095 : Int) * 1099511627776 - (1127956972189 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G007082P01LogUp - q11EdgeS002G007082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1127956972189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1127956972189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1127956972189 : Int) = (1 : Int) * 1099511627776 * (1127956972189 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G007082P01LogUp - q11EdgeS002G007082P01LogDown) / q11EdgeS002G007082P01LogDown) = N3.frac (1) (1127956972189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16613068358739401413964846889526464734480855046954047382864919479545064207284460454300129362338908848172636260297996210157780254602935007145387832115200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (182743751946133415553613315784791112079289405516494521211514114274995706280129064997301422985727997329898998863277958311735582800632285078599266153267200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1881799693061622743262475868324769850303783417390909972497969458064467823363133651957048424584018657229801713483434685321280157859280424 : Int) * 16613068358739401413964846889526464734480855046954047382864919479545064207284460454300129362338908848172636260297996210157780254602935007145387832115200000000000 - (7982621818756792184745064257893901383040948909736105689145133745445836548945935792491273209374201067898155404703647353631172130544485453 : Int) * 73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375) * (182743751946133415553613315784791112079289405516494521211514114274995706280129064997301422985727997329898998863277958311735582800632285078599266153267200000000000 : Int) = (4667622757811117415541140995818135703675374120858328453508947849262841382419794719052525371939406187128717111743416150460199280471294636410259575759312524071089 : Int) * 73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375 * 16613068358739401413964846889526464734480855046954047382864919479545064207284460454300129362338908848172636260297996210157780254602935007145387832115200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) / ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2))))) = N3.frac (4667622757811117415541140995818135703675374120858328453508947849262841382419794719052525371939406187128717111743416150460199280471294636410259575759312524071089) (182743751946133415553613315784791112079289405516494521211514114274995706280129064997301422985727997329898998863277958311735582800632285078599266153267200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G007082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (182743751946133415553613315784791112079289405516494521211514114274995706280129064997301422985727997329898998863277958311735582800632285078599266153267200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4667622757811117415541140995818135703675374120858328453508947849262841382419794719052525371939406187128717111743416150460199280471294636410259575759312524071089 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 182743751946133415553613315784791112079289405516494521211514114274995706280129064997301422985727997329898998863277958311735582800632285078599266153267200000000000) * (1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000 : Int) = (2519572808697538170508338875654639893323188756523691748034944866045097254534469065972964277678185434640414819192696780840310300974438003730100737571528944915466448231977 : Int) * 182743751946133415553613315784791112079289405516494521211514114274995706280129064997301422985727997329898998863277958311735582800632285078599266153267200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) / ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2))))) + ((q11EdgeS002G007082P01LogK : Rat) * L2.lo)) = N3.frac (2519572808697538170508338875654639893323188756523691748034944866045097254534469065972964277678185434640414819192696780840310300974438003730100737571528944915466448231977) (1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16613068358739401413964846889526464734480855046954047382864919479545064207284460454300129362338908848172636260297996210157780254602935007145387832115200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1881799693061622743262475868324769850303783417390909972497969458064467823363133651957048424584018657229801713483434685321280157859280424 : Int) * 16613068358739401413964846889526464734480855046954047382864919479545064207284460454300129362338908848172636260297996210157780254602935007145387832115200000000000 + (7982621818756792184745064257893901383040948909736105689145133745445836548945935792491273209374201067898155404703647353631172130544485453 : Int) * 73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375) * (36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000 : Int) = (933524551562223483108263322699629670620687702454400423867874950027771115348991182398985036068696599543230383950804476576738607978039623330407892309236900550211 : Int) * 73675006350005269822672008549587804584105504631716718428432594299368236201357429393324872237023448769184389133382946817946254190771484375 * 16613068358739401413964846889526464734480855046954047382864919479545064207284460454300129362338908848172636260297996210157780254602935007145387832115200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) / ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2))))) = N3.frac (933524551562223483108263322699629670620687702454400423867874950027771115348991182398985036068696599543230383950804476576738607978039623330407892309236900550211) (36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1127956972189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((933524551562223483108263322699629670620687702454400423867874950027771115348991182398985036068696599543230383950804476576738607978039623330407892309236900550211 : Int) * 1127956972189 + (1 : Int) * 36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000) * (36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000 : Int) = (933524551594626093571583894943191347016731172787243639105691252618394706676348377452658859305914846912077137010519385138312243912983513520238698878196900550211 : Int) * 36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000 * 1127956972189 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) / ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2))))) + ((q11EdgeS002G007082P01LogUp - q11EdgeS002G007082P01LogDown) / q11EdgeS002G007082P01LogDown)) = N3.frac (933524551594626093571583894943191347016731172787243639105691252618394706676348377452658859305914846912077137010519385138312243912983513520238698878196900550211) (36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G007082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((933524551594626093571583894943191347016731172787243639105691252618394706676348377452658859305914846912077137010519385138312243912983513520238698878196900550211 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000) * (1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000 : Int) = (2519572808699120329225939129392824345105566767994858466454652749100391406813619216331956077845670065279343251021609249296278659732447562790788287222241215900204383117783 : Int) * 36548750389226683110722663156958222415857881103298904242302822854999141256025812999460284597145599465979799772655591662347116560126457015719853230653440000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) / ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2))))) + ((q11EdgeS002G007082P01LogUp - q11EdgeS002G007082P01LogDown) / q11EdgeS002G007082P01LogDown)) + ((q11EdgeS002G007082P01LogK : Rat) * L2.hi)) = N3.frac (2519572808699120329225939129392824345105566767994858466454652749100391406813619216331956077845670065279343251021609249296278659732447562790788287222241215900204383117783) (1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1552330386338 : Int) * 1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000 ≤ (2519572808697538170508338875654639893323188756523691748034944866045097254534469065972964277678185434640414819192696780840310300974438003730100737571528944915466448231977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1755355123422411388147924149730195822790178930897399049917303140978106392660578434479467845179745086906483760421236576822316976030667013224525666640353213854268524593152 rfl
  have hInt114 : (2519572808697538170508338875654639893323188756523691748034944866045097254534469065972964277678185434640414819192696780840310300974438003730100737571528944915466448231977 : Int) * 1099511627776 < ((1552330386338 : Int)+1) * 1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29251829176547748117830887230654881109131669849617758788889381238648551481306965884803863665254887018311150352962234815725824756757645746170291887646786145731475406847 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) / ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2))))) + ((q11EdgeS002G007082P01LogK : Rat) * L2.lo))) = N3.frac (1552330386338) 1099511627776 := root129_rdn_cert (1552330386338 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1552330386340 : Int)-1) * 1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000 < (2519572808699120329225939129392824345105566767994858466454652749100391406813619216331956077845670065279343251021609249296278659732447562790788287222241215900204383117783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1710350077812095940023984618945977023703387389679639097756632205703753615648917994502731797605068105556285781491061285554510135827819640445299016359174452923520262340607 rfl
  have hInt118 : (2519572808699120329225939129392824345105566767994858466454652749100391406813619216331956077845670065279343251021609249296278659732447562790788287222241215900204383117783 : Int) * 1099511627776 ≤ (1552330386340 : Int) * 1784606952598959136265755036960850703899310600747016808706192522216754944141885400364271708844999973924794910774198811638042800787424658970695958528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74256874786863196241770418014873680195923211067377710949560316513001328492967405861539911239931868368509129283137526083532664959605018525396942168825547076479737659392 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) / ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2))))) + ((q11EdgeS002G007082P01LogUp - q11EdgeS002G007082P01LogDown) / q11EdgeS002G007082P01LogDown)) + ((q11EdgeS002G007082P01LogK : Rat) * L2.hi))) = N3.frac (1552330386340) 1099511627776 := root129_rup_cert (1552330386340 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G007082P01LogPositive.lo = N3.frac (776165193169) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G007082P01LogPositive.hi = N3.frac (388082596585) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1552330386338 : Int) * 549755813888 = (776165193169 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) / ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2))))) + ((q11EdgeS002G007082P01LogK : Rat) * L2.lo))) = q11EdgeS002G007082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1552330386340 : Int) * 274877906944 = (388082596585 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082P01LogY * q11EdgeS002G007082P01LogP6) / ((1 : Rat) - (q11EdgeS002G007082P01LogY ^ 2))))) + ((q11EdgeS002G007082P01LogUp - q11EdgeS002G007082P01LogDown) / q11EdgeS002G007082P01LogDown)) + ((q11EdgeS002G007082P01LogK : Rat) * L2.hi))) = q11EdgeS002G007082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G007082P01LogValue : QI := ⟨((776165193169 : Rat) / 549755813888), ((388082596585 : Rat) / 274877906944)⟩
theorem q11EdgeS002G007082P01LogValue_exact : logI q11EdgeS002G007082P01LogArgument = q11EdgeS002G007082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082P01LogArgument q11EdgeS002G007082P01LogK q11EdgeS002G007082P01LogPositive q11EdgeS002G007082P01LogValue q11EdgeS002G007082P01LogK_exact q11EdgeS002G007082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P01LogArgument = N3.frac (1617438496864420503670963230874898869765169) (394162294830939864123052426098217506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (394162294830939864123052426098217506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394162294830939864123052426098217506249999 rfl
  have hInt7 : (0 : Int) * 394162294830939864123052426098217506250000 < (1617438496864420503670963230874898869765169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1617438496864420503670963230874898869765168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P01LogPositive.lo = N3.frac (776165193169) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G007082P01LogPositive.hi = N3.frac (388082596585) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G007082P01LogValue.lo = N3.frac (776165193169) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G007082P01LogValue.hi = N3.frac (388082596585) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (776165193169 : Int) * 549755813888 = (776165193169 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G007082P01LogPositive.lo = q11EdgeS002G007082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (388082596585 : Int) * 274877906944 = (388082596585 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G007082P01LogPositive.hi = q11EdgeS002G007082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082P01AtanMagnitude : Rat := ((1268142119684457172487 : Rat) / 96198030887500000000)
def q11EdgeS002G007082P01AtanReduced : Rat := ((96198030887500000000 : Rat) / 1268142119684457172487)
def q11EdgeS002G007082P01AtanRatio : Rat := ((96198030887500000000 : Rat) / 1268142119684457172487)
def q11EdgeS002G007082P01AtanDown : Rat := ((10425768915 : Rat) / 137438953472)
def q11EdgeS002G007082P01AtanUp : Rat := ((83406151321 : Rat) / 1099511627776)
def q11EdgeS002G007082P01AtanIndex : Nat := 0
theorem q11EdgeS002G007082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082P01AtanArgument = q11EdgeS002G007082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082P01AtanArgument = N3.frac (1268142119684457172487) (96198030887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (96198030887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96198030887499999999 rfl
  have hInt5 : (0 : Int) * 96198030887500000000 ≤ (1268142119684457172487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268142119684457172487 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082P01AtanMagnitude = N3.frac (1268142119684457172487) (96198030887500000000) := rfl
  have hInt8 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1268142119684457172487 : Int) * 96198030887500000000 = (1268142119684457172487 : Int) * 96198030887500000000 := rfl
  have hBridge11 : q11EdgeS002G007082P01AtanArgument = q11EdgeS002G007082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082P01AtanMagnitude = q11EdgeS002G007082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G007082P01AtanMagnitude = N3.frac (1268142119684457172487) (96198030887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (96198030887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96198030887499999999 rfl
  have hInt5 : (1 : Int) * 96198030887500000000 < (1268142119684457172487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1171944088796957172486 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (96198030887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1268142119684457172487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1268142119684457172487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 96198030887500000000 * (1268142119684457172487 : Int) = (96198030887500000000 : Int) * 1 * (1268142119684457172487 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082P01AtanMagnitude) = N3.frac (96198030887500000000) (1268142119684457172487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082P01AtanReduced = N3.frac (96198030887500000000) (1268142119684457172487) := rfl
  have hInt14 : (1268142119684457172487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268142119684457172487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (96198030887500000000 : Int) * 1268142119684457172487 = (96198030887500000000 : Int) * 1268142119684457172487 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082P01AtanMagnitude) = q11EdgeS002G007082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082P01AtanIndex_exact : atIdx q11EdgeS002G007082P01AtanReduced = q11EdgeS002G007082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G007082P01AtanReduced = N3.frac (96198030887500000000) (1268142119684457172487) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1268142119684457172487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268142119684457172486 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (96198030887500000000 : Int) * 8 < (1 : Int) * 1268142119684457172487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498557872584457172486 rfl
  have hBridge13 : q11EdgeS002G007082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082P01AtanIndex]
theorem q11EdgeS002G007082P01AtanRatio_exact : (q11EdgeS002G007082P01AtanReduced - (q11EdgeS002G007082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082P01AtanReduced * ((q11EdgeS002G007082P01AtanIndex : Rat) / 4)) = q11EdgeS002G007082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G007082P01AtanReduced = N3.frac (96198030887500000000) (1268142119684457172487) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1268142119684457172487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1268142119684457172487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((96198030887500000000 : Int) * 1 - (0 : Int) * 1268142119684457172487) * (1268142119684457172487 : Int) = (96198030887500000000 : Int) * 1268142119684457172487 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082P01AtanReduced - ((q11EdgeS002G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (96198030887500000000) (1268142119684457172487) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1268142119684457172487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96198030887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1268142119684457172487 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082P01AtanReduced * ((q11EdgeS002G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082P01AtanReduced * ((q11EdgeS002G007082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1268142119684457172487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1268142119684457172487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (96198030887500000000 : Int) * 1 * (1268142119684457172487 : Int) = (96198030887500000000 : Int) * 1268142119684457172487 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P01AtanReduced - ((q11EdgeS002G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P01AtanReduced * ((q11EdgeS002G007082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (96198030887500000000) (1268142119684457172487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082P01AtanRatio = N3.frac (96198030887500000000) (1268142119684457172487) := rfl
  have hInt35 : (1268142119684457172487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1268142119684457172487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (96198030887500000000 : Int) * 1268142119684457172487 = (96198030887500000000 : Int) * 1268142119684457172487 := rfl
  have hBridge38 : ((q11EdgeS002G007082P01AtanReduced - ((q11EdgeS002G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P01AtanReduced * ((q11EdgeS002G007082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082P01AtanDown_exact : rdn q11EdgeS002G007082P01AtanRatio = q11EdgeS002G007082P01AtanDown := by
  have hBridge1 : q11EdgeS002G007082P01AtanRatio = N3.frac (96198030887500000000) (1268142119684457172487) := rfl
  have hInt2 : 0 < (1268142119684457172487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83406151320 : Int) * 1268142119684457172487 ≤ (96198030887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293665350689937267160 rfl
  have hInt4 : (96198030887500000000 : Int) * 1099511627776 < ((83406151320 : Int)+1) * 1268142119684457172487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 974476768994519905326 rfl
  have hBridge5 : (rdn q11EdgeS002G007082P01AtanRatio) = N3.frac (83406151320) 1099511627776 := root129_rdn_cert (83406151320 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83406151320 : Int) * 137438953472 = (10425768915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082P01AtanRatio) = q11EdgeS002G007082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082P01AtanUp_exact : rup q11EdgeS002G007082P01AtanRatio = q11EdgeS002G007082P01AtanUp := by
  have hBridge1 : q11EdgeS002G007082P01AtanRatio = N3.frac (96198030887500000000) (1268142119684457172487) := rfl
  have hInt2 : 0 < (1268142119684457172487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83406151321 : Int)-1) * 1268142119684457172487 < (96198030887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293665350689937267159 rfl
  have hInt4 : (96198030887500000000 : Int) * 1099511627776 ≤ (83406151321 : Int) * 1268142119684457172487 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 974476768994519905327 rfl
  have hBridge5 : (rup q11EdgeS002G007082P01AtanRatio) = N3.frac (83406151321) 1099511627776 := root129_rup_cert (83406151321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P01AtanUp = N3.frac (83406151321) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83406151321 : Int) * 1099511627776 = (83406151321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082P01AtanRatio) = q11EdgeS002G007082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082P01AtanH0 : Rat := ((184823913909924227231709205741507340393304083111459565274903362859409790236794671116801162015319463710359420135873 : Rat) / (77 * 2 ^ 370))
def q11EdgeS002G007082P01AtanH1 : Rat := ((9769527367333934747157752381867766464841272299828885934181791316820363031187009186331323317 : Rat) / (231 * 2 ^ 296))
def q11EdgeS002G007082P01AtanH2 : Rat := ((516855340981071851946460279826711942707521654778477967269557484572533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G007082P01AtanH3 : Rat := ((3907447406437504809948146466698022591179894391 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G007082P01AtanH4 : Rat := ((206805855329043566907599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G007082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P01AtanP1 : Rat := ((108696657468980277225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G007082P01AtanP2 : Rat := ((11814963344928825886523974076037853700625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G007082P01AtanP3 : Rat := ((1284247023712286061708151394575748256501962168738104655765625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G007082P01AtanP4 : Rat := ((139593358842011749941340832098664066825746580278402511249117762897651007125390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G007082P01AtanP5 : Rat := ((15173331510994600501839270010920479155826907417529039259744922432040727107625329379606770648916015625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G007082P01AtanP6 : Rat := ((1649290417913865038053526880338114549189681998863446782743205397610219229412733933511839327982812132612891778554931640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G007082P01AtanH6_exact : hsum (-q11EdgeS002G007082P01AtanDown ^ 2) 6 0 = q11EdgeS002G007082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge8 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (-108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082P01AtanH5_exact : hsum (-q11EdgeS002G007082P01AtanDown ^ 2) 5 1 = q11EdgeS002G007082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge8 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (-108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-108696657468980277225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH6)) = q11EdgeS002G007082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P01AtanDown ^ 2) 5 0 q11EdgeS002G007082P01AtanH6 q11EdgeS002G007082P01AtanH5 q11EdgeS002G007082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_594dc6996532c594 : q11EdgeS002G007082P01AtanH4 = N3.frac (206805855329043566907599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanH4_exact : hsum (-q11EdgeS002G007082P01AtanDown ^ 2) 4 2 = q11EdgeS002G007082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge8 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (-108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P01AtanH4 = N3.frac (206805855329043566907599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_594dc6996532c594
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-108696657468980277225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-108696657468980277225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH5) = N3.frac (-108696657468980277225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-108696657468980277225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206805855329043566907599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH5)) = N3.frac (206805855329043566907599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206805855329043566907599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206805855329043566907599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH5)) = q11EdgeS002G007082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P01AtanDown ^ 2) 4 1 q11EdgeS002G007082P01AtanH5 q11EdgeS002G007082P01AtanH4 q11EdgeS002G007082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e3875390990df40c : q11EdgeS002G007082P01AtanH3 = N3.frac (3907447406437504809948146466698022591179894391) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanH3_exact : hsum (-q11EdgeS002G007082P01AtanDown ^ 2) 3 3 = q11EdgeS002G007082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge8 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (-108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P01AtanH3 = N3.frac (3907447406437504809948146466698022591179894391) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e3875390990df40c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P01AtanH4 = N3.frac (206805855329043566907599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_594dc6996532c594
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-108696657468980277225 : Int) * (206805855329043566907599 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-2497678357697837566019992755441290553236975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH4) = N3.frac (-2497678357697837566019992755441290553236975) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-2497678357697837566019992755441290553236975 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3907447406437504809948146466698022591179894391 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH4)) = N3.frac (3907447406437504809948146466698022591179894391) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3907447406437504809948146466698022591179894391 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3907447406437504809948146466698022591179894391 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH4)) = q11EdgeS002G007082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P01AtanDown ^ 2) 3 2 q11EdgeS002G007082P01AtanH4 q11EdgeS002G007082P01AtanH3 q11EdgeS002G007082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_20626d4a99b29b0e : q11EdgeS002G007082P01AtanH2 = N3.frac (516855340981071851946460279826711942707521654778477967269557484572533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanH2_exact : hsum (-q11EdgeS002G007082P01AtanDown ^ 2) 2 4 = q11EdgeS002G007082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge8 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (-108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P01AtanH2 = N3.frac (516855340981071851946460279826711942707521654778477967269557484572533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_20626d4a99b29b0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P01AtanH3 = N3.frac (3907447406437504809948146466698022591179894391) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e3875390990df40c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-108696657468980277225 : Int) * (3907447406437504809948146466698022591179894391 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-424726472315592820175952119683189551998675071085610598337402544975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH3) = N3.frac (-424726472315592820175952119683189551998675071085610598337402544975) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-424726472315592820175952119683189551998675071085610598337402544975 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (516855340981071851946460279826711942707521654778477967269557484572533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH3)) = N3.frac (516855340981071851946460279826711942707521654778477967269557484572533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (516855340981071851946460279826711942707521654778477967269557484572533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (516855340981071851946460279826711942707521654778477967269557484572533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH3)) = q11EdgeS002G007082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P01AtanDown ^ 2) 2 3 q11EdgeS002G007082P01AtanH3 q11EdgeS002G007082P01AtanH2 q11EdgeS002G007082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_968be0b5d62a1fc7 : q11EdgeS002G007082P01AtanH1 = N3.frac (9769527367333934747157752381867766464841272299828885934181791316820363031187009186331323317) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanH1_exact : hsum (-q11EdgeS002G007082P01AtanDown ^ 2) 1 5 = q11EdgeS002G007082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge8 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (-108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P01AtanH1 = N3.frac (9769527367333934747157752381867766464841272299828885934181791316820363031187009186331323317) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_968be0b5d62a1fc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P01AtanH2 = N3.frac (516855340981071851946460279826711942707521654778477967269557484572533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_20626d4a99b29b0e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-108696657468980277225 : Int) * (516855340981071851946460279826711942707521654778477967269557484572533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-11236089591926514336380831200788645072973114896144090668211531899198991308016237392092185 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH2) = N3.frac (-11236089591926514336380831200788645072973114896144090668211531899198991308016237392092185) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-11236089591926514336380831200788645072973114896144090668211531899198991308016237392092185 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9769527367333934747157752381867766464841272299828885934181791316820363031187009186331323317 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH2)) = N3.frac (9769527367333934747157752381867766464841272299828885934181791316820363031187009186331323317) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9769527367333934747157752381867766464841272299828885934181791316820363031187009186331323317 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9769527367333934747157752381867766464841272299828885934181791316820363031187009186331323317 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH2)) = q11EdgeS002G007082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P01AtanDown ^ 2) 1 4 q11EdgeS002G007082P01AtanH2 q11EdgeS002G007082P01AtanH1 q11EdgeS002G007082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7dd482031f9496f2 : q11EdgeS002G007082P01AtanH0 = N3.frac (184823913909924227231709205741507340393304083111459565274903362859409790236794671116801162015319463710359420135873) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanH0_exact : hsum (-q11EdgeS002G007082P01AtanDown ^ 2) 0 6 = q11EdgeS002G007082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge8 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (-108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P01AtanH0 = N3.frac (184823913909924227231709205741507340393304083111459565274903362859409790236794671116801162015319463710359420135873) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7dd482031f9496f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P01AtanH1 = N3.frac (9769527367333934747157752381867766464841272299828885934181791316820363031187009186331323317) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_968be0b5d62a1fc7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-108696657468980277225 : Int) * (9769527367333934747157752381867766464841272299828885934181791316820363031187009186331323317 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-353971656626975120920560354138305541213734504863639890625115663961826975441975433424576609322778986302588851775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH1) = N3.frac (-353971656626975120920560354138305541213734504863639890625115663961826975441975433424576609322778986302588851775) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-353971656626975120920560354138305541213734504863639890625115663961826975441975433424576609322778986302588851775 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (184823913909924227231709205741507340393304083111459565274903362859409790236794671116801162015319463710359420135873 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH1)) = N3.frac (184823913909924227231709205741507340393304083111459565274903362859409790236794671116801162015319463710359420135873) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (184823913909924227231709205741507340393304083111459565274903362859409790236794671116801162015319463710359420135873 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (184823913909924227231709205741507340393304083111459565274903362859409790236794671116801162015319463710359420135873 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P01AtanDown ^ 2)) * q11EdgeS002G007082P01AtanH1)) = q11EdgeS002G007082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P01AtanDown ^ 2) 0 5 q11EdgeS002G007082P01AtanH1 q11EdgeS002G007082P01AtanH0 q11EdgeS002G007082P01AtanH1_exact hBridge33
theorem q11EdgeS002G007082P01AtanP0_exact : (q11EdgeS002G007082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G007082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0fb90b640089f6b7 : q11EdgeS002G007082P01AtanP1 = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanP1_exact : (q11EdgeS002G007082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G007082P01AtanP1 = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0fb90b640089f6b7
  have hBridge2 : q11EdgeS002G007082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge10 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (108696657468980277225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P01AtanP0 * (q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108696657468980277225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (108696657468980277225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P01AtanP0 * (q11EdgeS002G007082P01AtanDown ^ 2)) = q11EdgeS002G007082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01AtanDown ^ 2) 0 q11EdgeS002G007082P01AtanP0 q11EdgeS002G007082P01AtanP1 q11EdgeS002G007082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f8a1e1fa55fa1f03 : q11EdgeS002G007082P01AtanP2 = N3.frac (11814963344928825886523974076037853700625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanP2_exact : (q11EdgeS002G007082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G007082P01AtanP2 = N3.frac (11814963344928825886523974076037853700625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f8a1e1fa55fa1f03
  have hBridge2 : q11EdgeS002G007082P01AtanP1 = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0fb90b640089f6b7
  have hBridge3 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge10 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108696657468980277225 : Int) * (108696657468980277225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (11814963344928825886523974076037853700625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P01AtanP1 * (q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (11814963344928825886523974076037853700625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11814963344928825886523974076037853700625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (11814963344928825886523974076037853700625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P01AtanP1 * (q11EdgeS002G007082P01AtanDown ^ 2)) = q11EdgeS002G007082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01AtanDown ^ 2) 1 q11EdgeS002G007082P01AtanP1 q11EdgeS002G007082P01AtanP2 q11EdgeS002G007082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9b4c5f32beba31d8 : q11EdgeS002G007082P01AtanP3 = N3.frac (1284247023712286061708151394575748256501962168738104655765625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanP3_exact : (q11EdgeS002G007082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G007082P01AtanP3 = N3.frac (1284247023712286061708151394575748256501962168738104655765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9b4c5f32beba31d8
  have hBridge2 : q11EdgeS002G007082P01AtanP2 = N3.frac (11814963344928825886523974076037853700625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f8a1e1fa55fa1f03
  have hBridge3 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge10 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11814963344928825886523974076037853700625 : Int) * (108696657468980277225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1284247023712286061708151394575748256501962168738104655765625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P01AtanP2 * (q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (1284247023712286061708151394575748256501962168738104655765625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1284247023712286061708151394575748256501962168738104655765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1284247023712286061708151394575748256501962168738104655765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P01AtanP2 * (q11EdgeS002G007082P01AtanDown ^ 2)) = q11EdgeS002G007082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01AtanDown ^ 2) 2 q11EdgeS002G007082P01AtanP2 q11EdgeS002G007082P01AtanP3 q11EdgeS002G007082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2c50580c9449c382 : q11EdgeS002G007082P01AtanP4 = N3.frac (139593358842011749941340832098664066825746580278402511249117762897651007125390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanP4_exact : (q11EdgeS002G007082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G007082P01AtanP4 = N3.frac (139593358842011749941340832098664066825746580278402511249117762897651007125390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2c50580c9449c382
  have hBridge2 : q11EdgeS002G007082P01AtanP3 = N3.frac (1284247023712286061708151394575748256501962168738104655765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9b4c5f32beba31d8
  have hBridge3 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge10 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1284247023712286061708151394575748256501962168738104655765625 : Int) * (108696657468980277225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (139593358842011749941340832098664066825746580278402511249117762897651007125390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P01AtanP3 * (q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (139593358842011749941340832098664066825746580278402511249117762897651007125390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139593358842011749941340832098664066825746580278402511249117762897651007125390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (139593358842011749941340832098664066825746580278402511249117762897651007125390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P01AtanP3 * (q11EdgeS002G007082P01AtanDown ^ 2)) = q11EdgeS002G007082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01AtanDown ^ 2) 3 q11EdgeS002G007082P01AtanP3 q11EdgeS002G007082P01AtanP4 q11EdgeS002G007082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_89d54f31719a600b : q11EdgeS002G007082P01AtanP5 = N3.frac (15173331510994600501839270010920479155826907417529039259744922432040727107625329379606770648916015625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanP5_exact : (q11EdgeS002G007082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G007082P01AtanP5 = N3.frac (15173331510994600501839270010920479155826907417529039259744922432040727107625329379606770648916015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_89d54f31719a600b
  have hBridge2 : q11EdgeS002G007082P01AtanP4 = N3.frac (139593358842011749941340832098664066825746580278402511249117762897651007125390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2c50580c9449c382
  have hBridge3 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge10 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139593358842011749941340832098664066825746580278402511249117762897651007125390625 : Int) * (108696657468980277225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (15173331510994600501839270010920479155826907417529039259744922432040727107625329379606770648916015625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P01AtanP4 * (q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (15173331510994600501839270010920479155826907417529039259744922432040727107625329379606770648916015625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15173331510994600501839270010920479155826907417529039259744922432040727107625329379606770648916015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (15173331510994600501839270010920479155826907417529039259744922432040727107625329379606770648916015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P01AtanP4 * (q11EdgeS002G007082P01AtanDown ^ 2)) = q11EdgeS002G007082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01AtanDown ^ 2) 4 q11EdgeS002G007082P01AtanP4 q11EdgeS002G007082P01AtanP5 q11EdgeS002G007082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_107b9244b9126fb6 : q11EdgeS002G007082P01AtanP6 = N3.frac (1649290417913865038053526880338114549189681998863446782743205397610219229412733933511839327982812132612891778554931640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanP6_exact : (q11EdgeS002G007082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G007082P01AtanP6 = N3.frac (1649290417913865038053526880338114549189681998863446782743205397610219229412733933511839327982812132612891778554931640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_107b9244b9126fb6
  have hBridge2 : q11EdgeS002G007082P01AtanP5 = N3.frac (15173331510994600501839270010920479155826907417529039259744922432040727107625329379606770648916015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_89d54f31719a600b
  have hBridge3 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10425768915 : Int) * (10425768915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (108696657468980277225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P01AtanDown ^ 2) = (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanDown) := pow_two q11EdgeS002G007082P01AtanDown
  have hBridge10 : (q11EdgeS002G007082P01AtanDown ^ 2) = N3.frac (108696657468980277225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15173331510994600501839270010920479155826907417529039259744922432040727107625329379606770648916015625 : Int) * (108696657468980277225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1649290417913865038053526880338114549189681998863446782743205397610219229412733933511839327982812132612891778554931640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P01AtanP5 * (q11EdgeS002G007082P01AtanDown ^ 2)) = N3.frac (1649290417913865038053526880338114549189681998863446782743205397610219229412733933511839327982812132612891778554931640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1649290417913865038053526880338114549189681998863446782743205397610219229412733933511839327982812132612891778554931640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1649290417913865038053526880338114549189681998863446782743205397610219229412733933511839327982812132612891778554931640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P01AtanP5 * (q11EdgeS002G007082P01AtanDown ^ 2)) = q11EdgeS002G007082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P01AtanDown ^ 2) 5 q11EdgeS002G007082P01AtanP5 q11EdgeS002G007082P01AtanP6 q11EdgeS002G007082P01AtanP5_exact hBridge19
def q11EdgeS002G007082P01AtanSeries : QI := ⟨((473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265 : Rat) / (1001 * 2 ^ 481)), ((473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS002G007082P01AtanShifted : QI := ⟨((473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265 : Rat) / (1001 * 2 ^ 481)), ((473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS002G007082P01AtanPositive : QI := ⟨((891102447975629952313759717654349663713140004602153264430619343267683205707041359188830611306798966042477048757335610641413257132970532131815153980938020530265321 : Rat) / (95462799072265625 * 2 ^ 481)), ((891102447976172283441016150081263337363444116199248084446707540232619102942649110227750941704334354990347471836835091199967255229332991022082781557627709759841047 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G007082P01AtanValue : QI := ⟨((1643862107575 : Rat) / 1099511627776), ((1643862107577 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_620b3101a682bdf7 : q11EdgeS002G007082P01AtanSeries.lo = N3.frac (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c5a97f329856881 : q11EdgeS002G007082P01AtanSeries.hi = N3.frac (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanSeries_exact : atser q11EdgeS002G007082P01AtanRatio = q11EdgeS002G007082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082P01AtanRatio q11EdgeS002G007082P01AtanDown q11EdgeS002G007082P01AtanUp q11EdgeS002G007082P01AtanH0 q11EdgeS002G007082P01AtanP6 q11EdgeS002G007082P01AtanSeries
    q11EdgeS002G007082P01AtanDown_exact q11EdgeS002G007082P01AtanUp_exact q11EdgeS002G007082P01AtanH0_exact q11EdgeS002G007082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P01AtanDown = N3.frac (10425768915) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G007082P01AtanUp = N3.frac (83406151321) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082P01AtanH0 = N3.frac (184823913909924227231709205741507340393304083111459565274903362859409790236794671116801162015319463710359420135873) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7dd482031f9496f2
  have hBridge7 : q11EdgeS002G007082P01AtanP6 = N3.frac (1649290417913865038053526880338114549189681998863446782743205397610219229412733933511839327982812132612891778554931640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_107b9244b9126fb6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (10425768915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10425768915 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (10425768915 : Int) * (184823913909924227231709205741507340393304083111459565274903362859409790236794671116801162015319463710359420135873 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (1926931416390724118277750339539146754716833583846031615922500910128600106297444371367193889175196418545935805930009799787795 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanH0) = N3.frac (1926931416390724118277750339539146754716833583846031615922500910128600106297444371367193889175196418545935805930009799787795) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10425768915 : Int) * (1649290417913865038053526880338114549189681998863446782743205397610219229412733933511839327982812132612891778554931640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (17195120770893733261243752655146039356651025022485588797280869261864838928346535149173411250157692386480344833117069918778076171875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanP6) = N3.frac (17195120770893733261243752655146039356651025022485588797280869261864838928346535149173411250157692386480344833117069918778076171875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17195120770893733261243752655146039356651025022485588797280869261864838928346535149173411250157692386480344833117069918778076171875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (17195120770893733261243752655146039356651025022485588797280869261864838928346535149173411250157692386480344833117069918778076171875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanP6) / (13 : Rat)) = N3.frac (17195120770893733261243752655146039356651025022485588797280869261864838928346535149173411250157692386480344833117069918778076171875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((1926931416390724118277750339539146754716833583846031615922500910128600106297444371367193889175196418545935805930009799787795 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (17195120770893733261243752655146039356651025022485588797280869261864838928346535149173411250157692386480344833117069918778076171875 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanH0) - ((q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanP6) / (13 : Rat))) = N3.frac (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((1926931416390724118277750339539146754716833583846031615922500910128600106297444371367193889175196418545935805930009799787795 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (17195120770893733261243752655146039356651025022485588797280869261864838928346535149173411250157692386480344833117069918778076171875 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (473183169448709883137221306956593425181908870314892885595249041691744520116593089890688528323454713472123033949821603522017339220620846139702531015 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanH0) + ((q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanP6) / (13 : Rat))) = N3.frac (473183169448709883137221306956593425181908870314892885595249041691744520116593089890688528323454713472123033949821603522017339220620846139702531015) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((83406151321 : Int) * 137438953472 - (10425768915 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G007082P01AtanUp - q11EdgeS002G007082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((473183169448709883137221306956593425181908870314892885595249041691744520116593089890688528323454713472123033949821603522017339220620846139702531015 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanH0) + ((q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P01AtanUp - q11EdgeS002G007082P01AtanDown)) = N3.frac (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082P01AtanSeries.lo = N3.frac (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_620b3101a682bdf7
  have hBridge52 : q11EdgeS002G007082P01AtanSeries.hi = N3.frac (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4c5a97f329856881
  have hInt53 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanH0) - ((q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanP6) / (13 : Rat))) = q11EdgeS002G007082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanH0) + ((q11EdgeS002G007082P01AtanDown * q11EdgeS002G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P01AtanUp - q11EdgeS002G007082P01AtanDown)) = q11EdgeS002G007082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9b8a0e568eda0133 : q11EdgeS002G007082P01AtanShifted.lo = N3.frac (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94ee70d0cdfb126c : q11EdgeS002G007082P01AtanShifted.hi = N3.frac (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanShifted_exact : atanS q11EdgeS002G007082P01AtanReduced = q11EdgeS002G007082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082P01AtanReduced q11EdgeS002G007082P01AtanRatio q11EdgeS002G007082P01AtanIndex q11EdgeS002G007082P01AtanSeries q11EdgeS002G007082P01AtanShifted
    q11EdgeS002G007082P01AtanIndex_exact q11EdgeS002G007082P01AtanRatio_exact q11EdgeS002G007082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P01AtanSeries.lo = N3.frac (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_620b3101a682bdf7
  have hBridge5 : q11EdgeS002G007082P01AtanSeries.hi = N3.frac (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4c5a97f329856881
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082P01AtanSeries.lo) = N3.frac (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082P01AtanSeries.hi) = N3.frac (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082P01AtanShifted.lo = N3.frac (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9b8a0e568eda0133
  have hBridge17 : q11EdgeS002G007082P01AtanShifted.hi = N3.frac (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_94ee70d0cdfb126c
  have hInt18 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082P01AtanSeries.lo) = q11EdgeS002G007082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082P01AtanSeries.hi) = q11EdgeS002G007082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_141753e7f4643992 : q11EdgeS002G007082P01AtanPositive.lo = N3.frac (891102447975629952313759717654349663713140004602153264430619343267683205707041359188830611306798966042477048757335610641413257132970532131815153980938020530265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fcc29ac43d6c2a7 : q11EdgeS002G007082P01AtanPositive.hi = N3.frac (891102447976172283441016150081263337363444116199248084446707540232619102942649110227750941704334354990347471836835091199967255229332991022082781557627709759841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P01AtanPositive_exact : atanP q11EdgeS002G007082P01AtanMagnitude = q11EdgeS002G007082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082P01AtanMagnitude q11EdgeS002G007082P01AtanReduced q11EdgeS002G007082P01AtanShifted q11EdgeS002G007082P01AtanPositive
    q11EdgeS002G007082P01AtanReduced_exact q11EdgeS002G007082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P01AtanMagnitude = N3.frac (1268142119684457172487) (96198030887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96198030887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96198030887499999999 rfl
  have hInt7 : (1 : Int) * 96198030887500000000 < (1268142119684457172487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1171944088796957172486 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082P01AtanShifted.lo = N3.frac (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9b8a0e568eda0133
  have hBridge24 : q11EdgeS002G007082P01AtanShifted.hi = N3.frac (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_94ee70d0cdfb126c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (473183169454393989098314295217842434023283030774955346548749083710039611439872933073512835520716566923408013083621004179266342690241690954001306567 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (891102447975629952313759717654349663713140004602153264430619343267683205707041359188830611306798966042477048757335610641413257132970532131815153980938020530265321 : Int) * 100000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P01AtanShifted.hi) = N3.frac (891102447975629952313759717654349663713140004602153264430619343267683205707041359188830611306798966042477048757335610641413257132970532131815153980938020530265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (473183169448707235088622589321671193643999977824831961337395578911069738862726762705493562957041740766790509665194085548913039191853354315972062265 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (891102447976172283441016150081263337363444116199248084446707540232619102942649110227750941704334354990347471836835091199967255229332991022082781557627709759841047 : Int) * 200000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P01AtanShifted.lo) = N3.frac (891102447976172283441016150081263337363444116199248084446707540232619102942649110227750941704334354990347471836835091199967255229332991022082781557627709759841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082P01AtanPositive.lo = N3.frac (891102447975629952313759717654349663713140004602153264430619343267683205707041359188830611306798966042477048757335610641413257132970532131815153980938020530265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_141753e7f4643992
  have hBridge46 : q11EdgeS002G007082P01AtanPositive.hi = N3.frac (891102447976172283441016150081263337363444116199248084446707540232619102942649110227750941704334354990347471836835091199967255229332991022082781557627709759841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4fcc29ac43d6c2a7
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (891102447975629952313759717654349663713140004602153264430619343267683205707041359188830611306798966042477048757335610641413257132970532131815153980938020530265321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (891102447975629952313759717654349663713140004602153264430619343267683205707041359188830611306798966042477048757335610641413257132970532131815153980938020530265321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P01AtanShifted.hi) = q11EdgeS002G007082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (891102447976172283441016150081263337363444116199248084446707540232619102942649110227750941704334354990347471836835091199967255229332991022082781557627709759841047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (891102447976172283441016150081263337363444116199248084446707540232619102942649110227750941704334354990347471836835091199967255229332991022082781557627709759841047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P01AtanShifted.lo) = q11EdgeS002G007082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082P01AtanValue_exact : atanI q11EdgeS002G007082P01AtanArgument = q11EdgeS002G007082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082P01AtanArgument q11EdgeS002G007082P01AtanMagnitude q11EdgeS002G007082P01AtanPositive q11EdgeS002G007082P01AtanValue
    q11EdgeS002G007082P01AtanMagnitude_exact q11EdgeS002G007082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P01AtanArgument = N3.frac (1268142119684457172487) (96198030887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96198030887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96198030887499999999 rfl
  have hInt7 : (0 : Int) * 96198030887500000000 ≤ (1268142119684457172487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268142119684457172487 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P01AtanPositive.lo = N3.frac (891102447975629952313759717654349663713140004602153264430619343267683205707041359188830611306798966042477048757335610641413257132970532131815153980938020530265321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_141753e7f4643992
  have hBridge10 : q11EdgeS002G007082P01AtanPositive.hi = N3.frac (891102447976172283441016150081263337363444116199248084446707540232619102942649110227750941704334354990347471836835091199967255229332991022082781557627709759841047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4fcc29ac43d6c2a7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1643862107575 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (891102447975629952313759717654349663713140004602153264430619343267683205707041359188830611306798966042477048757335610641413257132970532131815153980938020530265321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 314666656150189100775480413618045504229366194806252256482366591242530434345681523705583799336536069167634972661098220557163545640101489636609428599329765873156096 rfl
  have hInt13 : (891102447975629952313759717654349663713140004602153264430619343267683205707041359188830611306798966042477048757335610641413257132970532131815153980938020530265321 : Int) * 1099511627776 < ((1643862107575 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 281355053075715025127263655867229663627679310871473749455212776697418050181636550662020725116923758852649061696454885658951151559713797684785771400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G007082P01AtanPositive.lo) = N3.frac (1643862107575) 1099511627776 := root129_rdn_cert (1643862107575 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1643862107577 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (891102447976172283441016150081263337363444116199248084446707540232619102942649110227750941704334354990347471836835091199967255229332991022082781557627709759841047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 314944327447597993555139811210683875919605317635406203442358388320718883264211054311847955521365130013623462585717242065341327376327963439040707045711621990121471 rfl
  have hInt17 : (891102447976172283441016150081263337363444116199248084446707540232619102942649110227750941704334354990347471836835091199967255229332991022082781557627709759841047 : Int) * 1099511627776 ≤ (1643862107577 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 281077381778306132347604258274591291937440188042319802495220979619229601263107020055756568932094698006660571771835864150773369823487323882354492954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G007082P01AtanPositive.hi) = N3.frac (1643862107577) 1099511627776 := root129_rup_cert (1643862107577 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082P01AtanValue.lo = N3.frac (1643862107575) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G007082P01AtanValue.hi = N3.frac (1643862107577) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643862107575 : Int) * 1099511627776 = (1643862107575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082P01AtanPositive.lo) = q11EdgeS002G007082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643862107577 : Int) * 1099511627776 = (1643862107577 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082P01AtanPositive.hi) = q11EdgeS002G007082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082P01 : EV := ⟨⟨((-401248044865 : Rat) / 1099511627776), ((-200624022431 : Rat) / 549755813888)⟩, ⟨((776165193169 : Rat) / 1099511627776), ((388082596585 : Rat) / 549755813888)⟩, ⟨((1643862107575 : Rat) / 1099511627776), ((1643862107577 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G007082P01AtU_exact : edge q11EdgeS002G007082P01U q11EdgeS002G007082Y = q11EdgeS002G007082P01 := by
  refine q11Edge082_exact q11EdgeS002G007082P01U q11EdgeS002G007082Y q11EdgeS002G007082P01LogArgument q11EdgeS002G007082P01AtanArgument q11EdgeS002G007082P01LogValue q11EdgeS002G007082P01AtanValue q11EdgeS002G007082P01
    q11EdgeS002G007082P01LogArgument_exact q11EdgeS002G007082P01AtanArgument_exact q11EdgeS002G007082P01LogValue_exact q11EdgeS002G007082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P01U = N3.frac (1268142119684457172487) (627823458331193502500) := rfl
  have hBridge5 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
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
  have hInt17 : 0 < (627823458331193502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627823458331193502499 rfl
  have hInt18 : (0 : Int) * 627823458331193502500 ≤ (1268142119684457172487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268142119684457172487 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082P01LogValue.lo = N3.frac (776165193169) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G007082P01LogValue.hi = N3.frac (388082596585) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (776165193169 : Int) * (1099511627776 : Int) = (776165193169 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.lo) = N3.frac (776165193169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (388082596585 : Int) * (549755813888 : Int) = (388082596585 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.hi) = N3.frac (388082596585) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082P01AtanValue.lo = N3.frac (1643862107575) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G007082P01AtanValue.hi = N3.frac (1643862107577) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((776165193169 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-323346434607 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.lo) - (1 : Rat)) = N3.frac (-323346434607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1268142119684457172487 : Int) * (-323346434607 : Int) * (690299192625688276450609725440000 : Int) = (-410049232974932698597859865057609 : Int) * 627823458331193502500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.lo) - (1 : Rat))) = N3.frac (-410049232974932698597859865057609) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (1643862107575 : Int) * (4314369953910551727816310784 : Int) = (988351861245566860767578125 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082P01AtanValue.lo) = N3.frac (988351861245566860767578125) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-410049232974932698597859865057609 : Int) * 4314369953910551727816310784 + (988351861245566860767578125 : Int) * 690299192625688276450609725440000) * (690299192625688276450609725440000 : Int) = (-251912935175642000875047365057609 : Int) * 690299192625688276450609725440000 * 4314369953910551727816310784 := rfl
  have hBridge57 : ((q11EdgeS002G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P01AtanValue.lo)) = N3.frac (-251912935175642000875047365057609) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((388082596585 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-161673217303 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.hi) - (1 : Rat)) = N3.frac (-161673217303) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627823458331193502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1268142119684457172487 : Int) * (-161673217303 : Int) * (345149596312844138225304862720000 : Int) = (-205024616486832278239087703942561 : Int) * 627823458331193502500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.hi) - (1 : Rat))) = N3.frac (-205024616486832278239087703942561) (345149596312844138225304862720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (1643862107577 : Int) * (4314369953910551727816310784 : Int) = (988351861246769336153671875 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082P01AtanValue.hi) = N3.frac (988351861246769336153671875) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-205024616486832278239087703942561 : Int) * 4314369953910551727816310784 + (988351861246769336153671875 : Int) * 345149596312844138225304862720000) * (345149596312844138225304862720000 : Int) = (-125956467587090731346793953942561 : Int) * 345149596312844138225304862720000 * 4314369953910551727816310784 := rfl
  have hBridge77 : ((q11EdgeS002G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P01AtanValue.hi)) = N3.frac (-125956467587090731346793953942561) (345149596312844138225304862720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690299192625688276450609725440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-401248044865 : Int) * 690299192625688276450609725440000 ≤ (-251912935175642000875047365057609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145341852801829334363076261052416 rfl
  have hInt80 : (-251912935175642000875047365057609 : Int) * 1099511627776 < ((-401248044865 : Int)+1) * 690299192625688276450609725440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544957339823858942087533464387583 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P01AtanValue.lo))) = N3.frac (-401248044865) 1099511627776 := root129_rdn_cert (-401248044865 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345149596312844138225304862720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-401248044862 : Int)-1) * 345149596312844138225304862720000 < (-125956467587090731346793953942561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185311090437969700266198291185663 rfl
  have hInt84 : (-125956467587090731346793953942561 : Int) * 1099511627776 ≤ (-401248044862 : Int) * 345149596312844138225304862720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159838505874874437959106571534336 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P01AtanValue.hi))) = N3.frac (-401248044862) 1099511627776 := root129_rup_cert (-401248044862 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082P01.g.lo = N3.frac (-401248044865) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-401248044865 : Int) * 1099511627776 = (-401248044865 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P01AtanValue.lo))) = q11EdgeS002G007082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082P01.g.hi = N3.frac (-200624022431) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-401248044862 : Int) * 549755813888 = (-200624022431 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P01AtanValue.hi))) = q11EdgeS002G007082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082P01.l.lo = N3.frac (776165193169) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (776165193169 : Int) * 1099511627776 = (776165193169 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.lo) = q11EdgeS002G007082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082P01.l.hi = N3.frac (388082596585) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (388082596585 : Int) * 549755813888 = (388082596585 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P01LogValue.hi) = q11EdgeS002G007082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082P01.a.lo = N3.frac (1643862107575) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1643862107575 : Int) * 1099511627776 = (1643862107575 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G007082P01AtanValue.lo = q11EdgeS002G007082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082P01.a.hi = N3.frac (1643862107577) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1643862107577 : Int) * 1099511627776 = (1643862107577 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G007082P01AtanValue.hi = q11EdgeS002G007082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082P01_exact : edge (q11EdgeS002G007082X - pinnedEdge 1) q11EdgeS002G007082Y = q11EdgeS002G007082P01 := by
  rw [q11EdgeS002G007082P01U_exact]
  exact q11EdgeS002G007082P01AtU_exact

end Li2Lean.P0.Q11Data
end
