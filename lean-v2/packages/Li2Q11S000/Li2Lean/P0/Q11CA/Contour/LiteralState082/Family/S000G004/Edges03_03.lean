/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G004.Coordinates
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
def q11EdgeS000G004082P03U : Rat := ((22267384566468390879 : Rat) / 12500148908064511250)
def q11EdgeS000G004082P03LogArgument : Rat := ((495846176540758481092581437043530392641 : Rat) / 156253722723786392926486591701376562500)
def q11EdgeS000G004082P03AtanArgument : Rat := ((7422461522156130293 : Rat) / 32932776250000000)
theorem q11EdgeS000G004082P03U_exact : q11EdgeS000G004082X - pinnedEdge 3 = q11EdgeS000G004082P03U := by
  have hBridge1 : q11EdgeS000G004082X = N3.frac (120319910536034841641) (50000595632258045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50000595632258045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12500148908064511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120319910536034841641 : Int) * 32 - (20 : Int) * 50000595632258045000) * (12500148908064511250 : Int) = (22267384566468390879 : Int) * 50000595632258045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G004082X - pinnedEdge 3) = N3.frac (22267384566468390879) (12500148908064511250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G004082P03U = N3.frac (22267384566468390879) (12500148908064511250) := rfl
  have hInt9 : (12500148908064511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12500148908064511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22267384566468390879 : Int) * 12500148908064511250 = (22267384566468390879 : Int) * 12500148908064511250 := rfl
  have hBridge12 : (q11EdgeS000G004082X - pinnedEdge 3) = q11EdgeS000G004082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G004082P03LogArgument_exact : q11EdgeS000G004082P03U ^ 2 + q11EdgeS000G004082Y ^ 2 = q11EdgeS000G004082P03LogArgument := by
  have hBridge1 : q11EdgeS000G004082P03U = N3.frac (22267384566468390879) (12500148908064511250) := rfl
  have hInt2 : (12500148908064511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12500148908064511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156253722723786392926486591701376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22267384566468390879 : Int) * (22267384566468390879 : Int) * (156253722723786392926486591701376562500 : Int) = (495836415430994688016018937043530392641 : Int) * 12500148908064511250 * 12500148908064511250 := rfl
  have hBridge6 : (q11EdgeS000G004082P03U * q11EdgeS000G004082P03U) = N3.frac (495836415430994688016018937043530392641) (156253722723786392926486591701376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03U ^ 2) = (q11EdgeS000G004082P03U * q11EdgeS000G004082P03U) := pow_two q11EdgeS000G004082P03U
  have hBridge8 : (q11EdgeS000G004082P03U ^ 2) = N3.frac (495836415430994688016018937043530392641) (156253722723786392926486591701376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt10 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79038663000000 : Int) * (79038663000000 : Int) * (100002382543223291472951418688881 : Int) = (6247110248827569000000000000 : Int) * 10000119126451609 * 10000119126451609 := rfl
  have hBridge14 : (q11EdgeS000G004082Y * q11EdgeS000G004082Y) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G004082Y ^ 2) = (q11EdgeS000G004082Y * q11EdgeS000G004082Y) := pow_two q11EdgeS000G004082Y
  have hBridge16 : (q11EdgeS000G004082Y ^ 2) = N3.frac (6247110248827569000000000000) (100002382543223291472951418688881) := hBridge15.trans hBridge14
  have hInt17 : (156253722723786392926486591701376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100002382543223291472951418688881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156253722723786392926486591701376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((495836415430994688016018937043530392641 : Int) * 100002382543223291472951418688881 + (6247110248827569000000000000 : Int) * 156253722723786392926486591701376562500) * (156253722723786392926486591701376562500 : Int) = (495846176540758481092581437043530392641 : Int) * 156253722723786392926486591701376562500 * 100002382543223291472951418688881 := rfl
  have hBridge21 : ((q11EdgeS000G004082P03U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = N3.frac (495846176540758481092581437043530392641) (156253722723786392926486591701376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G004082P03LogArgument = N3.frac (495846176540758481092581437043530392641) (156253722723786392926486591701376562500) := rfl
  have hInt23 : (156253722723786392926486591701376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156253722723786392926486591701376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (495846176540758481092581437043530392641 : Int) * 156253722723786392926486591701376562500 = (495846176540758481092581437043530392641 : Int) * 156253722723786392926486591701376562500 := rfl
  have hBridge26 : ((q11EdgeS000G004082P03U ^ 2) + (q11EdgeS000G004082Y ^ 2)) = q11EdgeS000G004082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G004082P03AtanArgument_exact : q11EdgeS000G004082P03U / q11EdgeS000G004082Y = q11EdgeS000G004082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G004082P03U = N3.frac (22267384566468390879) (12500148908064511250) := rfl
  have hBridge2 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
  have hInt3 : (12500148908064511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32932776250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79038663000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22267384566468390879 : Int) * 10000119126451609 * (32932776250000000 : Int) = (7422461522156130293 : Int) * 12500148908064511250 * (79038663000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G004082P03U / q11EdgeS000G004082Y) = N3.frac (7422461522156130293) (32932776250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G004082P03AtanArgument = N3.frac (7422461522156130293) (32932776250000000) := rfl
  have hInt10 : (32932776250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32932776250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7422461522156130293 : Int) * 32932776250000000 = (7422461522156130293 : Int) * 32932776250000000 := rfl
  have hBridge13 : (q11EdgeS000G004082P03U / q11EdgeS000G004082Y) = q11EdgeS000G004082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G004082P03LogK : Int := 2
def q11EdgeS000G004082P03LogDown : Rat := ((872281036239 : Rat) / 1099511627776)
def q11EdgeS000G004082P03LogUp : Rat := ((54517564765 : Rat) / 68719476736)
def q11EdgeS000G004082P03LogY : Rat := ((-227230591537 : Rat) / 1971792664015)
theorem q11EdgeS000G004082P03LogK_exact : logRed q11EdgeS000G004082P03LogArgument = q11EdgeS000G004082P03LogK := by
  have hBridge1 : q11EdgeS000G004082P03LogArgument = N3.frac (495846176540758481092581437043530392641) (156253722723786392926486591701376562500) := rfl
  have hInt2 : (156253722723786392926486591701376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-54135024965669972011939689146541644539 : Int) * 495846176540758481092581437043530392641 + (171788835992191845687129689695830547135 : Int) * 156253722723786392926486591701376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G004082P03LogArgument.num = (495846176540758481092581437043530392641 : Int) ∧ q11EdgeS000G004082P03LogArgument.den = (156253722723786392926486591701376562500 : Nat) := N3.canonical hInt2 (-54135024965669972011939689146541644539) (171788835992191845687129689695830547135) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 495846176540758481092581437043530392641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (495846176540758481092581437043530392641 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 495846176540758481092581437043530392641 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156253722723786392926486591701376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156253722723786392926486591701376562500 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156253722723786392926486591701376562500 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (156253722723786392926486591701376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (495846176540758481092581437043530392641 : Int) * 1 * (625014890895145571705946366805506250000 : Int) = (495846176540758481092581437043530392641 : Int) * 156253722723786392926486591701376562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G004082P03LogArgument / pow2z (2 : Int)) = N3.frac (495846176540758481092581437043530392641) (625014890895145571705946366805506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (625014890895145571705946366805506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625014890895145571705946366805506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (495846176540758481092581437043530392641 : Int) * 3 ≤ (4 : Int) * 625014890895145571705946366805506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1012521033958306843546041156091433822077 rfl
  have hBridge42 : (q11EdgeS000G004082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (625014890895145571705946366805506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625014890895145571705946366805506249999 rfl
  have hInt45 : (2 : Int) * 625014890895145571705946366805506250000 ≤ (495846176540758481092581437043530392641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237508747831984299865851577519578677923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G004082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G004082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G004082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 495846176540758481092581437043530392641 : Int) - (Nat.log2 156253722723786392926486591701376562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G004082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G004082P03LogDown_exact : rdn (q11EdgeS000G004082P03LogArgument / pow2z q11EdgeS000G004082P03LogK) = q11EdgeS000G004082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P03LogArgument = N3.frac (495846176540758481092581437043530392641) (156253722723786392926486591701376562500) := rfl
  have hInt10 : (156253722723786392926486591701376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (495846176540758481092581437043530392641 : Int) * 1 * (625014890895145571705946366805506250000 : Int) = (495846176540758481092581437043530392641 : Int) * 156253722723786392926486591701376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P03LogArgument / pow2z q11EdgeS000G004082P03LogK) = N3.frac (495846176540758481092581437043530392641) (625014890895145571705946366805506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (625014890895145571705946366805506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872281036239 : Int) * 625014890895145571705946366805506250000 ≤ (495846176540758481092581437043530392641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12116773366558966309183061443327846416 rfl
  have hInt18 : (495846176540758481092581437043530392641 : Int) * 1099511627776 < ((872281036239 : Int)+1) * 625014890895145571705946366805506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612898117528586605396763305362178403583 rfl
  have hBridge19 : (rdn (q11EdgeS000G004082P03LogArgument / pow2z q11EdgeS000G004082P03LogK)) = N3.frac (872281036239) 1099511627776 := root129_rdn_cert (872281036239 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P03LogDown = N3.frac (872281036239) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872281036239 : Int) * 1099511627776 = (872281036239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G004082P03LogArgument / pow2z q11EdgeS000G004082P03LogK)) = q11EdgeS000G004082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P03LogUp_exact : rup (q11EdgeS000G004082P03LogArgument / pow2z q11EdgeS000G004082P03LogK) = q11EdgeS000G004082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G004082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G004082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P03LogArgument = N3.frac (495846176540758481092581437043530392641) (156253722723786392926486591701376562500) := rfl
  have hInt10 : (156253722723786392926486591701376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (625014890895145571705946366805506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (495846176540758481092581437043530392641 : Int) * 1 * (625014890895145571705946366805506250000 : Int) = (495846176540758481092581437043530392641 : Int) * 156253722723786392926486591701376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P03LogArgument / pow2z q11EdgeS000G004082P03LogK) = N3.frac (495846176540758481092581437043530392641) (625014890895145571705946366805506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (625014890895145571705946366805506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872281036240 : Int)-1) * 625014890895145571705946366805506250000 < (495846176540758481092581437043530392641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12116773366558966309183061443327846415 rfl
  have hInt18 : (495846176540758481092581437043530392641 : Int) * 1099511627776 ≤ (872281036240 : Int) * 625014890895145571705946366805506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 612898117528586605396763305362178403584 rfl
  have hBridge19 : (rup (q11EdgeS000G004082P03LogArgument / pow2z q11EdgeS000G004082P03LogK)) = N3.frac (872281036240) 1099511627776 := root129_rup_cert (872281036240 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G004082P03LogUp = N3.frac (54517564765) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872281036240 : Int) * 68719476736 = (54517564765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G004082P03LogArgument / pow2z q11EdgeS000G004082P03LogK)) = q11EdgeS000G004082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G004082P03LogY_exact : logCoordinate q11EdgeS000G004082P03LogDown = q11EdgeS000G004082P03LogY := by
  have hBridge1 : q11EdgeS000G004082P03LogDown = N3.frac (872281036239) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872281036239 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227230591537 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G004082P03LogDown - (1 : Rat)) = N3.frac (-227230591537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872281036239 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971792664015 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G004082P03LogDown + (1 : Rat)) = N3.frac (1971792664015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227230591537 : Int) * 1099511627776 * (1971792664015 : Int) = (-227230591537 : Int) * 1099511627776 * (1971792664015 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G004082P03LogDown - (1 : Rat)) / (q11EdgeS000G004082P03LogDown + (1 : Rat))) = N3.frac (-227230591537) (1971792664015) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G004082P03LogDown = ((q11EdgeS000G004082P03LogDown - (1 : Rat)) / (q11EdgeS000G004082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G004082P03LogDown = N3.frac (-227230591537) (1971792664015) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt23 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227230591537 : Int) * 1971792664015 = (-227230591537 : Int) * 1971792664015 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G004082P03LogDown = q11EdgeS000G004082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G004082P03LogH0 : Rat := ((618414108516193042124842882901371020396703945486168510847467284631833733378304442657392554807765963226878198209221608699170812 : Rat) / 615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125)
def q11EdgeS000G004082P03LogH1 : Rat := ((53208584533249039545869183327385142003000975379248578754392035540898902946648596188720890183946282823 : Rat) / 158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125)
def q11EdgeS000G004082P03LogH2 : Rat := ((8223820426547400023217260101062401961877676573315940388099794301407602074592 : Rat) / 40728715508208924063110396188294686455386469625972530611075086667675443703125)
def q11EdgeS000G004082P03LogH3 : Rat := ((1512137650482641329144914047079105206293053730960943 : Rat) / 10475583444456388807666328211534531355962840887083125)
def q11EdgeS000G004082P03LogH4 : Rat := ((43232333084069371859323796 : Rat) / 384908664676473696916102275)
def q11EdgeS000G004082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P03LogP1 : Rat := ((51633741730254936022369 : Rat) / 3887966309863370675920225)
def q11EdgeS000G004082P03LogP2 : Rat := ((2666043285066669994373413889892241327268372161 : Rat) / 15116282026632595682058193667437996184650564050625)
def q11EdgeS000G004082P03LogP3 : Rat := ((137657790422812874791175884794432567970579998296604014504902912869409 : Rat) / 58771595249940727363795665495374727929850605520883882555663905725361390625)
def q11EdgeS000G004082P03LogP4 : Rat := ((7107786797849081406624900655495629768063364698465501516406977844762314653193018910799809921 : Rat) / 228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625)
def q11EdgeS000G004082P03LogP5 : Rat := ((367001627793855219761505767731334480246185411748699776837658657640850920764302871137157925140324003687701004122849 : Rat) / 888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625)
def q11EdgeS000G004082P03LogP6 : Rat := ((18949667264091072033370694693370959226522802373364334453300791268240738195802623134897646276251077032200980492008885839466016393888009281 : Rat) / 3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625)
theorem q11EdgeS000G004082P03LogH6_exact : hsum (q11EdgeS000G004082P03LogY ^ 2) 6 0 = q11EdgeS000G004082P03LogH6 := by
  have hBridge1 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt2 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge6 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge8 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G004082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G004082P03LogH5_exact : hsum (q11EdgeS000G004082P03LogY ^ 2) 5 1 = q11EdgeS000G004082P03LogH5 := by
  have hBridge1 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt2 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge6 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge8 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51633741730254936022369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887966309863370675920225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH6)) = q11EdgeS000G004082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 5 0 q11EdgeS000G004082P03LogH6 q11EdgeS000G004082P03LogH5 q11EdgeS000G004082P03LogH6_exact hBridge32
theorem q11EdgeS000G004082P03LogH4_exact : hsum (q11EdgeS000G004082P03LogY ^ 2) 4 2 = q11EdgeS000G004082P03LogH4 := by
  have hBridge1 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt2 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge6 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge8 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P03LogH4 = N3.frac (43232333084069371859323796) (384908664676473696916102275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42767629408497077435122475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51633741730254936022369 : Int) * (1 : Int) * (42767629408497077435122475 : Int) = (51633741730254936022369 : Int) * 3887966309863370675920225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH5) = N3.frac (51633741730254936022369) (42767629408497077435122475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42767629408497077435122475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384908664676473696916102275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42767629408497077435122475 + (51633741730254936022369 : Int) * 9) * (384908664676473696916102275 : Int) = (43232333084069371859323796 : Int) * 9 * 42767629408497077435122475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH5)) = N3.frac (43232333084069371859323796) (384908664676473696916102275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384908664676473696916102275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384908664676473696916102275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43232333084069371859323796 : Int) * 384908664676473696916102275 = (43232333084069371859323796 : Int) * 384908664676473696916102275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH5)) = q11EdgeS000G004082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 4 1 q11EdgeS000G004082P03LogH5 q11EdgeS000G004082P03LogH4 q11EdgeS000G004082P03LogH5_exact hBridge32
theorem q11EdgeS000G004082P03LogH3_exact : hsum (q11EdgeS000G004082P03LogY ^ 2) 3 3 = q11EdgeS000G004082P03LogH3 := by
  have hBridge1 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt2 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge6 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge8 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P03LogH3 = N3.frac (1512137650482641329144914047079105206293053730960943) (10475583444456388807666328211534531355962840887083125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P03LogH4 = N3.frac (43232333084069371859323796) (384908664676473696916102275) := rfl
  have hInt19 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384908664676473696916102275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1496511920636626972523761173076361622280405841011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51633741730254936022369 : Int) * (43232333084069371859323796 : Int) * (1496511920636626972523761173076361622280405841011875 : Int) = (2232247120859193803021839143249083430378269992724 : Int) * 3887966309863370675920225 * 384908664676473696916102275 := rfl
  have hBridge23 : ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH4) = N3.frac (2232247120859193803021839143249083430378269992724) (1496511920636626972523761173076361622280405841011875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1496511920636626972523761173076361622280405841011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10475583444456388807666328211534531355962840887083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1496511920636626972523761173076361622280405841011875 + (2232247120859193803021839143249083430378269992724 : Int) * 7) * (10475583444456388807666328211534531355962840887083125 : Int) = (1512137650482641329144914047079105206293053730960943 : Int) * 7 * 1496511920636626972523761173076361622280405841011875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH4)) = N3.frac (1512137650482641329144914047079105206293053730960943) (10475583444456388807666328211534531355962840887083125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10475583444456388807666328211534531355962840887083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10475583444456388807666328211534531355962840887083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1512137650482641329144914047079105206293053730960943 : Int) * 10475583444456388807666328211534531355962840887083125 = (1512137650482641329144914047079105206293053730960943 : Int) * 10475583444456388807666328211534531355962840887083125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH4)) = q11EdgeS000G004082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 3 2 q11EdgeS000G004082P03LogH4 q11EdgeS000G004082P03LogH3 q11EdgeS000G004082P03LogH4_exact hBridge32
theorem q11EdgeS000G004082P03LogH2_exact : hsum (q11EdgeS000G004082P03LogY ^ 2) 2 4 = q11EdgeS000G004082P03LogH2 := by
  have hBridge1 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt2 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge6 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge8 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P03LogH2 = N3.frac (8223820426547400023217260101062401961877676573315940388099794301407602074592) (40728715508208924063110396188294686455386469625972530611075086667675443703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P03LogH3 = N3.frac (1512137650482641329144914047079105206293053730960943) (10475583444456388807666328211534531355962840887083125) := rfl
  have hInt19 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10475583444456388807666328211534531355962840887083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40728715508208924063110396188294686455386469625972530611075086667675443703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51633741730254936022369 : Int) * (1512137650482641329144914047079105206293053730960943 : Int) * (40728715508208924063110396188294686455386469625972530611075086667675443703125 : Int) = (78077324905615210595180863403464670800382648121434265884776967872513333967 : Int) * 3887966309863370675920225 * 10475583444456388807666328211534531355962840887083125 := rfl
  have hBridge23 : ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH3) = N3.frac (78077324905615210595180863403464670800382648121434265884776967872513333967) (40728715508208924063110396188294686455386469625972530611075086667675443703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40728715508208924063110396188294686455386469625972530611075086667675443703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40728715508208924063110396188294686455386469625972530611075086667675443703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40728715508208924063110396188294686455386469625972530611075086667675443703125 + (78077324905615210595180863403464670800382648121434265884776967872513333967 : Int) * 5) * (40728715508208924063110396188294686455386469625972530611075086667675443703125 : Int) = (8223820426547400023217260101062401961877676573315940388099794301407602074592 : Int) * 5 * 40728715508208924063110396188294686455386469625972530611075086667675443703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH3)) = N3.frac (8223820426547400023217260101062401961877676573315940388099794301407602074592) (40728715508208924063110396188294686455386469625972530611075086667675443703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40728715508208924063110396188294686455386469625972530611075086667675443703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40728715508208924063110396188294686455386469625972530611075086667675443703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8223820426547400023217260101062401961877676573315940388099794301407602074592 : Int) * 40728715508208924063110396188294686455386469625972530611075086667675443703125 = (8223820426547400023217260101062401961877676573315940388099794301407602074592 : Int) * 40728715508208924063110396188294686455386469625972530611075086667675443703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH3)) = q11EdgeS000G004082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 2 3 q11EdgeS000G004082P03LogH3 q11EdgeS000G004082P03LogH2 q11EdgeS000G004082P03LogH3_exact hBridge32
theorem q11EdgeS000G004082P03LogH1_exact : hsum (q11EdgeS000G004082P03LogY ^ 2) 1 5 = q11EdgeS000G004082P03LogH1 := by
  have hBridge1 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt2 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge6 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge8 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P03LogH1 = N3.frac (53208584533249039545869183327385142003000975379248578754392035540898902946648596188720890183946282823) (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P03LogH2 = N3.frac (8223820426547400023217260101062401961877676573315940388099794301407602074592) (40728715508208924063110396188294686455386469625972530611075086667675443703125) := rfl
  have hInt19 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40728715508208924063110396188294686455386469625972530611075086667675443703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51633741730254936022369 : Int) * (8223820426547400023217260101062401961877676573315940388099794301407602074592 : Int) * (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 : Int) = (424626619940343436470016938830247468053508593746284792531357364272290780679523470294834836918548448 : Int) * 3887966309863370675920225 * 40728715508208924063110396188294686455386469625972530611075086667675443703125 := rfl
  have hBridge23 : ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH2) = N3.frac (424626619940343436470016938830247468053508593746284792531357364272290780679523470294834836918548448) (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 + (424626619940343436470016938830247468053508593746284792531357364272290780679523470294834836918548448 : Int) * 3) * (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 : Int) = (53208584533249039545869183327385142003000975379248578754392035540898902946648596188720890183946282823 : Int) * 3 * 158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH2)) = N3.frac (53208584533249039545869183327385142003000975379248578754392035540898902946648596188720890183946282823) (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53208584533249039545869183327385142003000975379248578754392035540898902946648596188720890183946282823 : Int) * 158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 = (53208584533249039545869183327385142003000975379248578754392035540898902946648596188720890183946282823 : Int) * 158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH2)) = q11EdgeS000G004082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 1 4 q11EdgeS000G004082P03LogH2 q11EdgeS000G004082P03LogH1 q11EdgeS000G004082P03LogH2_exact hBridge32
theorem q11EdgeS000G004082P03LogH0_exact : hsum (q11EdgeS000G004082P03LogY ^ 2) 0 6 = q11EdgeS000G004082P03LogH0 := by
  have hBridge1 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt2 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge6 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge8 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G004082P03LogH0 = N3.frac (618414108516193042124842882901371020396703945486168510847467284631833733378304442657392554807765963226878198209221608699170812) (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G004082P03LogH1 = N3.frac (53208584533249039545869183327385142003000975379248578754392035540898902946648596188720890183946282823) (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125) := rfl
  have hInt19 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51633741730254936022369 : Int) * (53208584533249039545869183327385142003000975379248578754392035540898902946648596188720890183946282823 : Int) * (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 : Int) = (2747358311622218290578757104862139930144625268082165214998256400219495952917239630411451149345124756481749425872458728467687 : Int) * 3887966309863370675920225 * 158351873739926088328197499165664683604842400356506881885582034529879836497907218155278166041083203125 := rfl
  have hBridge23 : ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH1) = N3.frac (2747358311622218290578757104862139930144625268082165214998256400219495952917239630411451149345124756481749425872458728467687) (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 + (2747358311622218290578757104862139930144625268082165214998256400219495952917239630411451149345124756481749425872458728467687 : Int) * 1) * (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 : Int) = (618414108516193042124842882901371020396703945486168510847467284631833733378304442657392554807765963226878198209221608699170812 : Int) * 1 * 615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH1)) = N3.frac (618414108516193042124842882901371020396703945486168510847467284631833733378304442657392554807765963226878198209221608699170812) (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (618414108516193042124842882901371020396703945486168510847467284631833733378304442657392554807765963226878198209221608699170812 : Int) * 615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 = (618414108516193042124842882901371020396703945486168510847467284631833733378304442657392554807765963226878198209221608699170812 : Int) * 615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G004082P03LogY ^ 2) * q11EdgeS000G004082P03LogH1)) = q11EdgeS000G004082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 0 5 q11EdgeS000G004082P03LogH1 q11EdgeS000G004082P03LogH0 q11EdgeS000G004082P03LogH1_exact hBridge32
theorem q11EdgeS000G004082P03LogP0_exact : (q11EdgeS000G004082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P03LogP0 := by
  have hBridge1 : q11EdgeS000G004082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G004082P03LogP1_exact : (q11EdgeS000G004082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P03LogP1 := by
  have hBridge1 : q11EdgeS000G004082P03LogP1 = N3.frac (51633741730254936022369) (3887966309863370675920225) := rfl
  have hBridge2 : q11EdgeS000G004082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt4 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge8 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge10 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51633741730254936022369 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1 * 3887966309863370675920225 := rfl
  have hBridge15 : (q11EdgeS000G004082P03LogP0 * (q11EdgeS000G004082P03LogY ^ 2)) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51633741730254936022369 : Int) * 3887966309863370675920225 = (51633741730254936022369 : Int) * 3887966309863370675920225 := rfl
  have hBridge19 : (q11EdgeS000G004082P03LogP0 * (q11EdgeS000G004082P03LogY ^ 2)) = q11EdgeS000G004082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 0 q11EdgeS000G004082P03LogP0 q11EdgeS000G004082P03LogP1 q11EdgeS000G004082P03LogP0_exact hBridge19
theorem q11EdgeS000G004082P03LogP2_exact : (q11EdgeS000G004082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P03LogP2 := by
  have hBridge1 : q11EdgeS000G004082P03LogP2 = N3.frac (2666043285066669994373413889892241327268372161) (15116282026632595682058193667437996184650564050625) := rfl
  have hBridge2 : q11EdgeS000G004082P03LogP1 = N3.frac (51633741730254936022369) (3887966309863370675920225) := rfl
  have hBridge3 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt4 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge8 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge10 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge9.trans hBridge8
  have hInt11 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15116282026632595682058193667437996184650564050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51633741730254936022369 : Int) * (51633741730254936022369 : Int) * (15116282026632595682058193667437996184650564050625 : Int) = (2666043285066669994373413889892241327268372161 : Int) * 3887966309863370675920225 * 3887966309863370675920225 := rfl
  have hBridge15 : (q11EdgeS000G004082P03LogP1 * (q11EdgeS000G004082P03LogY ^ 2)) = N3.frac (2666043285066669994373413889892241327268372161) (15116282026632595682058193667437996184650564050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15116282026632595682058193667437996184650564050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15116282026632595682058193667437996184650564050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2666043285066669994373413889892241327268372161 : Int) * 15116282026632595682058193667437996184650564050625 = (2666043285066669994373413889892241327268372161 : Int) * 15116282026632595682058193667437996184650564050625 := rfl
  have hBridge19 : (q11EdgeS000G004082P03LogP1 * (q11EdgeS000G004082P03LogY ^ 2)) = q11EdgeS000G004082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 1 q11EdgeS000G004082P03LogP1 q11EdgeS000G004082P03LogP2 q11EdgeS000G004082P03LogP1_exact hBridge19
theorem q11EdgeS000G004082P03LogP3_exact : (q11EdgeS000G004082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P03LogP3 := by
  have hBridge1 : q11EdgeS000G004082P03LogP3 = N3.frac (137657790422812874791175884794432567970579998296604014504902912869409) (58771595249940727363795665495374727929850605520883882555663905725361390625) := rfl
  have hBridge2 : q11EdgeS000G004082P03LogP2 = N3.frac (2666043285066669994373413889892241327268372161) (15116282026632595682058193667437996184650564050625) := rfl
  have hBridge3 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt4 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge8 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge10 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge9.trans hBridge8
  have hInt11 : (15116282026632595682058193667437996184650564050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58771595249940727363795665495374727929850605520883882555663905725361390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2666043285066669994373413889892241327268372161 : Int) * (51633741730254936022369 : Int) * (58771595249940727363795665495374727929850605520883882555663905725361390625 : Int) = (137657790422812874791175884794432567970579998296604014504902912869409 : Int) * 15116282026632595682058193667437996184650564050625 * 3887966309863370675920225 := rfl
  have hBridge15 : (q11EdgeS000G004082P03LogP2 * (q11EdgeS000G004082P03LogY ^ 2)) = N3.frac (137657790422812874791175884794432567970579998296604014504902912869409) (58771595249940727363795665495374727929850605520883882555663905725361390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58771595249940727363795665495374727929850605520883882555663905725361390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58771595249940727363795665495374727929850605520883882555663905725361390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137657790422812874791175884794432567970579998296604014504902912869409 : Int) * 58771595249940727363795665495374727929850605520883882555663905725361390625 = (137657790422812874791175884794432567970579998296604014504902912869409 : Int) * 58771595249940727363795665495374727929850605520883882555663905725361390625 := rfl
  have hBridge19 : (q11EdgeS000G004082P03LogP2 * (q11EdgeS000G004082P03LogY ^ 2)) = q11EdgeS000G004082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 2 q11EdgeS000G004082P03LogP2 q11EdgeS000G004082P03LogP3 q11EdgeS000G004082P03LogP2_exact hBridge19
theorem q11EdgeS000G004082P03LogP4_exact : (q11EdgeS000G004082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P03LogP4 := by
  have hBridge1 : q11EdgeS000G004082P03LogP4 = N3.frac (7107786797849081406624900655495629768063364698465501516406977844762314653193018910799809921) (228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625) := rfl
  have hBridge2 : q11EdgeS000G004082P03LogP3 = N3.frac (137657790422812874791175884794432567970579998296604014504902912869409) (58771595249940727363795665495374727929850605520883882555663905725361390625) := rfl
  have hBridge3 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt4 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge8 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge10 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge9.trans hBridge8
  have hInt11 : (58771595249940727363795665495374727929850605520883882555663905725361390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137657790422812874791175884794432567970579998296604014504902912869409 : Int) * (51633741730254936022369 : Int) * (228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625 : Int) = (7107786797849081406624900655495629768063364698465501516406977844762314653193018910799809921 : Int) * 58771595249940727363795665495374727929850605520883882555663905725361390625 * 3887966309863370675920225 := rfl
  have hBridge15 : (q11EdgeS000G004082P03LogP3 * (q11EdgeS000G004082P03LogY ^ 2)) = N3.frac (7107786797849081406624900655495629768063364698465501516406977844762314653193018910799809921) (228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7107786797849081406624900655495629768063364698465501516406977844762314653193018910799809921 : Int) * 228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625 = (7107786797849081406624900655495629768063364698465501516406977844762314653193018910799809921 : Int) * 228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625 := rfl
  have hBridge19 : (q11EdgeS000G004082P03LogP3 * (q11EdgeS000G004082P03LogY ^ 2)) = q11EdgeS000G004082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 3 q11EdgeS000G004082P03LogP3 q11EdgeS000G004082P03LogP4 q11EdgeS000G004082P03LogP3_exact hBridge19
theorem q11EdgeS000G004082P03LogP5_exact : (q11EdgeS000G004082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P03LogP5 := by
  have hBridge1 : q11EdgeS000G004082P03LogP5 = N3.frac (367001627793855219761505767731334480246185411748699776837658657640850920764302871137157925140324003687701004122849) (888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625) := rfl
  have hBridge2 : q11EdgeS000G004082P03LogP4 = N3.frac (7107786797849081406624900655495629768063364698465501516406977844762314653193018910799809921) (228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625) := rfl
  have hBridge3 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt4 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge8 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge10 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge9.trans hBridge8
  have hInt11 : (228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7107786797849081406624900655495629768063364698465501516406977844762314653193018910799809921 : Int) * (51633741730254936022369 : Int) * (888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625 : Int) = (367001627793855219761505767731334480246185411748699776837658657640850920764302871137157925140324003687701004122849 : Int) * 228501982308695654153243144539198677640465224179663610224505100331716935783415899213965607562890625 * 3887966309863370675920225 := rfl
  have hBridge15 : (q11EdgeS000G004082P03LogP4 * (q11EdgeS000G004082P03LogY ^ 2)) = N3.frac (367001627793855219761505767731334480246185411748699776837658657640850920764302871137157925140324003687701004122849) (888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (367001627793855219761505767731334480246185411748699776837658657640850920764302871137157925140324003687701004122849 : Int) * 888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625 = (367001627793855219761505767731334480246185411748699776837658657640850920764302871137157925140324003687701004122849 : Int) * 888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625 := rfl
  have hBridge19 : (q11EdgeS000G004082P03LogP4 * (q11EdgeS000G004082P03LogY ^ 2)) = q11EdgeS000G004082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 4 q11EdgeS000G004082P03LogP4 q11EdgeS000G004082P03LogP5 q11EdgeS000G004082P03LogP4_exact hBridge19
theorem q11EdgeS000G004082P03LogP6_exact : (q11EdgeS000G004082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P03LogP6 := by
  have hBridge1 : q11EdgeS000G004082P03LogP6 = N3.frac (18949667264091072033370694693370959226522802373364334453300791268240738195802623134897646276251077032200980492008885839466016393888009281) (3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625) := rfl
  have hBridge2 : q11EdgeS000G004082P03LogP5 = N3.frac (367001627793855219761505767731334480246185411748699776837658657640850920764302871137157925140324003687701004122849) (888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625) := rfl
  have hBridge3 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hInt4 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge8 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge10 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge9.trans hBridge8
  have hInt11 : (888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (367001627793855219761505767731334480246185411748699776837658657640850920764302871137157925140324003687701004122849 : Int) * (51633741730254936022369 : Int) * (3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625 : Int) = (18949667264091072033370694693370959226522802373364334453300791268240738195802623134897646276251077032200980492008885839466016393888009281 : Int) * 888408008953204651997495131019493334006579105653804250551903359641578986183819917787851520430621700534482610076982900390625 * 3887966309863370675920225 := rfl
  have hBridge15 : (q11EdgeS000G004082P03LogP5 * (q11EdgeS000G004082P03LogY ^ 2)) = N3.frac (18949667264091072033370694693370959226522802373364334453300791268240738195802623134897646276251077032200980492008885839466016393888009281) (3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18949667264091072033370694693370959226522802373364334453300791268240738195802623134897646276251077032200980492008885839466016393888009281 : Int) * 3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625 = (18949667264091072033370694693370959226522802373364334453300791268240738195802623134897646276251077032200980492008885839466016393888009281 : Int) * 3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625 := rfl
  have hBridge19 : (q11EdgeS000G004082P03LogP5 * (q11EdgeS000G004082P03LogY ^ 2)) = q11EdgeS000G004082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03LogY ^ 2) 5 q11EdgeS000G004082P03LogP5 q11EdgeS000G004082P03LogP6 q11EdgeS000G004082P03LogP5_exact hBridge19
def q11EdgeS000G004082P03LogPositive : QI := ⟨((1269699135867 : Rat) / 1099511627776), ((9919524499 : Rat) / 8589934592)⟩
theorem q11EdgeS000G004082P03LogPositive_exact : logPos q11EdgeS000G004082P03LogArgument q11EdgeS000G004082P03LogK = q11EdgeS000G004082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G004082P03LogArgument q11EdgeS000G004082P03LogK q11EdgeS000G004082P03LogDown q11EdgeS000G004082P03LogUp q11EdgeS000G004082P03LogY q11EdgeS000G004082P03LogH0 q11EdgeS000G004082P03LogP6 q11EdgeS000G004082P03LogPositive
    q11EdgeS000G004082P03LogDown_exact q11EdgeS000G004082P03LogUp_exact q11EdgeS000G004082P03LogY_exact q11EdgeS000G004082P03LogH0_exact q11EdgeS000G004082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P03LogDown = N3.frac (872281036239) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P03LogUp = N3.frac (54517564765) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G004082P03LogY = N3.frac (-227230591537) (1971792664015) := rfl
  have hBridge7 : q11EdgeS000G004082P03LogH0 = N3.frac (618414108516193042124842882901371020396703945486168510847467284631833733378304442657392554807765963226878198209221608699170812) (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125) := rfl
  have hBridge8 : q11EdgeS000G004082P03LogP6 = N3.frac (18949667264091072033370694693370959226522802373364334453300791268240738195802623134897646276251077032200980492008885839466016393888009281) (3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872281036239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872281036238 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G004082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971792664015 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971792664014 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227230591537 : Int) * 1 < (0 : Int) * 1971792664015 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227230591536 rfl
  have hBridge16 : q11EdgeS000G004082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G004082P03LogY) = N3.frac (227230591537) (1971792664015) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227230591537) (1971792664015))
  have hInt18 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227230591537 : Int) * (618414108516193042124842882901371020396703945486168510847467284631833733378304442657392554807765963226878198209221608699170812 : Int) * (1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875 : Int) = (-140522603692961054305311607684862959793052329937883871771532392265146728496583259907114406454988353145498122316930160233035328692164618044 : Int) * 1971792664015 * 615666750204570823834264125796508880466559320218086345632469028231614237425387203026981103658420838470396448783349149970703125 := rfl
  have hBridge22 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogH0) = N3.frac (-140522603692961054305311607684862959793052329937883871771532392265146728496583259907114406454988353145498122316930160233035328692164618044) (1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-140522603692961054305311607684862959793052329937883871771532392265146728496583259907114406454988353145498122316930160233035328692164618044 : Int) * (1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875 : Int) = (-281045207385922108610623215369725919586104659875767743543064784530293456993166519814228812909976706290996244633860320466070657384329236088 : Int) * 1 * 1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogH0)) = N3.frac (-281045207385922108610623215369725919586104659875767743543064784530293456993166519814228812909976706290996244633860320466070657384329236088) (1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6810769845705043194528012160853016126847872125517905104700444201785781063485260970710430854739994435375476907495749010968636416822514900437704269991116943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227230591537 : Int) * (18949667264091072033370694693370959226522802373364334453300791268240738195802623134897646276251077032200980492008885839466016393888009281 : Int) * (6810769845705043194528012160853016126847872125517905104700444201785781063485260970710430854739994435375476907495749010968636416822514900437704269991116943359375 : Int) = (4305944101848738696783300359175309897619884362918525250641848302072507381553780185439073511301517548760383194270576430762165725392111940252976054897 : Int) * 1971792664015 * 3454100408222855467731200225642511125329571902007016254002220467727507356457711397775828819988629901442643494374066379300123727984928259433837890625 := rfl
  have hBridge32 : ((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) = N3.frac (4305944101848738696783300359175309897619884362918525250641848302072507381553780185439073511301517548760383194270576430762165725392111940252976054897) (6810769845705043194528012160853016126847872125517905104700444201785781063485260970710430854739994435375476907495749010968636416822514900437704269991116943359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971792664015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227230591537 : Int) * (-227230591537 : Int) * (3887966309863370675920225 : Int) = (51633741730254936022369 : Int) * 1971792664015 * 1971792664015 := rfl
  have hBridge37 : (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) = N3.frac (51633741730254936022369) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G004082P03LogY ^ 2) = (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogY) := pow_two q11EdgeS000G004082P03LogY
  have hBridge39 : (q11EdgeS000G004082P03LogY ^ 2) = N3.frac (51633741730254936022369) (3887966309863370675920225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887966309863370675920225 - (51633741730254936022369 : Int) * 1) * (3887966309863370675920225 : Int) = (3836332568133115739897856 : Int) * 1 * 3887966309863370675920225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2)) = N3.frac (3836332568133115739897856) (3887966309863370675920225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6810769845705043194528012160853016126847872125517905104700444201785781063485260970710430854739994435375476907495749010968636416822514900437704269991116943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887966309863370675920225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6720320108446465831211476383855595630654484783480183289298962335932838148014938162112334703810954331919341245926002415876138980127741882096134022758400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3836332568133115739897856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4305944101848738696783300359175309897619884362918525250641848302072507381553780185439073511301517548760383194270576430762165725392111940252976054897 : Int) * 3887966309863370675920225 * (6720320108446465831211476383855595630654484783480183289298962335932838148014938162112334703810954331919341245926002415876138980127741882096134022758400000000000 : Int) = (4305944101848738696783300359175309897619884362918525250641848302072507381553780185439073511301517548760383194270576430762165725392111940252976054897 : Int) * 6810769845705043194528012160853016126847872125517905104700444201785781063485260970710430854739994435375476907495749010968636416822514900437704269991116943359375 * (3836332568133115739897856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) / ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2))) = N3.frac (4305944101848738696783300359175309897619884362918525250641848302072507381553780185439073511301517548760383194270576430762165725392111940252976054897) (6720320108446465831211476383855595630654484783480183289298962335932838148014938162112334703810954331919341245926002415876138980127741882096134022758400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6720320108446465831211476383855595630654484783480183289298962335932838148014938162112334703810954331919341245926002415876138980127741882096134022758400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3360160054223232915605738191927797815327242391740091644649481167966419074007469081056167351905477165959670622963001207938069490063870941048067011379200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4305944101848738696783300359175309897619884362918525250641848302072507381553780185439073511301517548760383194270576430762165725392111940252976054897 : Int) * (3360160054223232915605738191927797815327242391740091644649481167966419074007469081056167351905477165959670622963001207938069490063870941048067011379200000000000 : Int) = (4305944101848738696783300359175309897619884362918525250641848302072507381553780185439073511301517548760383194270576430762165725392111940252976054897 : Int) * 1 * 6720320108446465831211476383855595630654484783480183289298962335932838148014938162112334703810954331919341245926002415876138980127741882096134022758400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) / ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2)))) = N3.frac (4305944101848738696783300359175309897619884362918525250641848302072507381553780185439073511301517548760383194270576430762165725392111940252976054897) (3360160054223232915605738191927797815327242391740091644649481167966419074007469081056167351905477165959670622963001207938069490063870941048067011379200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G004082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G004082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G004082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G004082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((54517564765 : Int) * 1099511627776 - (872281036239 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G004082P03LogUp - q11EdgeS000G004082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872281036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872281036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872281036239 : Int) = (1 : Int) * 1099511627776 * (872281036239 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G004082P03LogUp - q11EdgeS000G004082P03LogDown) / q11EdgeS000G004082P03LogDown) = N3.frac (1) (872281036239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3360160054223232915605738191927797815327242391740091644649481167966419074007469081056167351905477165959670622963001207938069490063870941048067011379200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (155239394505113360700985104467064259068118598498392233982806029960048561219145071544794931658033045067336782780890655806738810440950837476420695925719040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-281045207385922108610623215369725919586104659875767743543064784530293456993166519814228812909976706290996244633860320466070657384329236088 : Int) * 3360160054223232915605738191927797815327242391740091644649481167966419074007469081056167351905477165959670622963001207938069490063870941048067011379200000000000 - (4305944101848738696783300359175309897619884362918525250641848302072507381553780185439073511301517548760383194270576430762165725392111940252976054897 : Int) * 1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875) * (155239394505113360700985104467064259068118598498392233982806029960048561219145071544794931658033045067336782780890655806738810440950837476420695925719040000000000 : Int) = (-35939429407276890307508427638011173805097876937607710649058142543212394789036410841170602848824225877070393218398914460947754868310180493688797019027150814703819 : Int) * 1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875 * 3360160054223232915605738191927797815327242391740091644649481167966419074007469081056167351905477165959670622963001207938069490063870941048067011379200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) / ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2))))) = N3.frac (-35939429407276890307508427638011173805097876937607710649058142543212394789036410841170602848824225877070393218398914460947754868310180493688797019027150814703819) (155239394505113360700985104467064259068118598498392233982806029960048561219145071544794931658033045067336782780890655806738810440950837476420695925719040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G004082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (155239394505113360700985104467064259068118598498392233982806029960048561219145071544794931658033045067336782780890655806738810440950837476420695925719040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35939429407276890307508427638011173805097876937607710649058142543212394789036410841170602848824225877070393218398914460947754868310180493688797019027150814703819 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 155239394505113360700985104467064259068118598498392233982806029960048561219145071544794931658033045067336782780890655806738810440950837476420695925719040000000000) * (7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000 : Int) = (8753323623966205779915025870187425731135279435100436807694114054368082048970930340994863570606153982399695970653130777803602539071577171351137721040598892846143515723457 : Int) * 155239394505113360700985104467064259068118598498392233982806029960048561219145071544794931658033045067336782780890655806738810440950837476420695925719040000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) / ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2))))) + ((q11EdgeS000G004082P03LogK : Rat) * L2.lo)) = N3.frac (8753323623966205779915025870187425731135279435100436807694114054368082048970930340994863570606153982399695970653130777803602539071577171351137721040598892846143515723457) (7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3360160054223232915605738191927797815327242391740091644649481167966419074007469081056167351905477165959670622963001207938069490063870941048067011379200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-281045207385922108610623215369725919586104659875767743543064784530293456993166519814228812909976706290996244633860320466070657384329236088 : Int) * 3360160054223232915605738191927797815327242391740091644649481167966419074007469081056167351905477165959670622963001207938069490063870941048067011379200000000000 + (4305944101848738696783300359175309897619884362918525250641848302072507381553780185439073511301517548760383194270576430762165725392111940252976054897 : Int) * 1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875) * (776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000 : Int) = (-179697147034395105362488020912141984259550391515338166669622354050265440029624555795575167798448277423130664984467275268985768030538781903312829378738879136156681 : Int) * 1213967181531328250957906917441443329201762198133847926239942165258792881656806947849460742305702487675533011459715525994618474046435546875 * 3360160054223232915605738191927797815327242391740091644649481167966419074007469081056167351905477165959670622963001207938069490063870941048067011379200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) / ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2))))) = N3.frac (-179697147034395105362488020912141984259550391515338166669622354050265440029624555795575167798448277423130664984467275268985768030538781903312829378738879136156681) (776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872281036239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-179697147034395105362488020912141984259550391515338166669622354050265440029624555795575167798448277423130664984467275268985768030538781903312829378738879136156681 : Int) * 872281036239 + (1 : Int) * 776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000) * (776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000 : Int) = (-179697147033505258007933251839108582082181103648635842543490480074997092834110026890503622772434579474213096844713076682346771310647953236769577673702079136156681 : Int) * 776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000 * 872281036239 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) / ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2))))) + ((q11EdgeS000G004082P03LogUp - q11EdgeS000G004082P03LogDown) / q11EdgeS000G004082P03LogDown)) = N3.frac (-179697147033505258007933251839108582082181103648635842543490480074997092834110026890503622772434579474213096844713076682346771310647953236769577673702079136156681) (776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G004082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-179697147033505258007933251839108582082181103648635842543490480074997092834110026890503622772434579474213096844713076682346771310647953236769577673702079136156681 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000) * (7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000 : Int) = (8753323623994322904242772748078035306821979943733965648441002908138089895171126509109608464003400082268707870690843923048381551363685138047834942972661229878630048528703 : Int) * 776196972525566803504925522335321295340592992491961169914030149800242806095725357723974658290165225336683913904453279033694052204754187382103479628595200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) / ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2))))) + ((q11EdgeS000G004082P03LogUp - q11EdgeS000G004082P03LogDown) / q11EdgeS000G004082P03LogDown)) + ((q11EdgeS000G004082P03LogK : Rat) * L2.hi)) = N3.frac (8753323623994322904242772748078035306821979943733965648441002908138089895171126509109608464003400082268707870690843923048381551363685138047834942972661229878630048528703) (7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269699135867 : Int) * 7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000 ≤ (8753323623966205779915025870187425731135279435100436807694114054368082048970930340994863570606153982399695970653130777803602539071577171351137721040598892846143515723457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3861221052764910598827174658653953507286559789247223051971771112550164300630149299272567946654535990686108387545883892278390328686196575423780529150658497205656335941632 rfl
  have hInt115 : (8753323623966205779915025870187425731135279435100436807694114054368082048970930340994863570606153982399695970653130777803602539071577171351137721040598892846143515723457 : Int) * 1099511627776 < ((1269699135867 : Int)+1) * 7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3718827507055077716650613645401918517523918653057085247969929569092831852648418647250622075710358787992445459177292660785028149875856035729573764097341502794343664058367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) / ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2))))) + ((q11EdgeS000G004082P03LogK : Rat) * L2.lo))) = N3.frac (1269699135867) 1099511627776 := root129_rdn_cert (1269699135867 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269699135872 : Int)-1) * 7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000 < (8753323623994322904242772748078035306821979943733965648441002908138089895171126509109608464003400082268707870690843923048381551363685138047834942972661229878630048528703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4456131951466096768922061270607214650303083160684029068617129689847724861876784399369461719839691467152469117292863450721859675461146300349351231450651574700109388054527 rfl
  have hInt119 : (8753323623994322904242772748078035306821979943733965648441002908138089895171126509109608464003400082268707870690843923048381551363685138047834942972661229878630048528703 : Int) * 1099511627776 ≤ (1269699135872 : Int) * 7580048559819988315477788304055872024810478442304308299941700681642996153278567946523190022364894778678553846723176553063418478562052611153354293248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3123916608353891546555727033448657374507395281620279231324570991795271291401783547153728302525203311526084729430313102341558803100906310804003061797348425299890611945472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) / ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2))))) + ((q11EdgeS000G004082P03LogUp - q11EdgeS000G004082P03LogDown) / q11EdgeS000G004082P03LogDown)) + ((q11EdgeS000G004082P03LogK : Rat) * L2.hi))) = N3.frac (1269699135872) 1099511627776 := root129_rup_cert (1269699135872 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G004082P03LogPositive.lo = N3.frac (1269699135867) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G004082P03LogPositive.hi = N3.frac (9919524499) (8589934592) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269699135867 : Int) * 1099511627776 = (1269699135867 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) / ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2))))) + ((q11EdgeS000G004082P03LogK : Rat) * L2.lo))) = q11EdgeS000G004082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269699135872 : Int) * 8589934592 = (9919524499 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G004082P03LogY * q11EdgeS000G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G004082P03LogY) * q11EdgeS000G004082P03LogP6) / ((1 : Rat) - (q11EdgeS000G004082P03LogY ^ 2))))) + ((q11EdgeS000G004082P03LogUp - q11EdgeS000G004082P03LogDown) / q11EdgeS000G004082P03LogDown)) + ((q11EdgeS000G004082P03LogK : Rat) * L2.hi))) = q11EdgeS000G004082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G004082P03LogValue : QI := ⟨((1269699135867 : Rat) / 1099511627776), ((9919524499 : Rat) / 8589934592)⟩
theorem q11EdgeS000G004082P03LogValue_exact : logI q11EdgeS000G004082P03LogArgument = q11EdgeS000G004082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G004082P03LogArgument q11EdgeS000G004082P03LogK q11EdgeS000G004082P03LogPositive q11EdgeS000G004082P03LogValue q11EdgeS000G004082P03LogK_exact q11EdgeS000G004082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P03LogArgument = N3.frac (495846176540758481092581437043530392641) (156253722723786392926486591701376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156253722723786392926486591701376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156253722723786392926486591701376562499 rfl
  have hInt7 : (0 : Int) * 156253722723786392926486591701376562500 < (495846176540758481092581437043530392641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495846176540758481092581437043530392640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G004082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P03LogPositive.lo = N3.frac (1269699135867) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G004082P03LogPositive.hi = N3.frac (9919524499) (8589934592) := rfl
  have hBridge11 : q11EdgeS000G004082P03LogValue.lo = N3.frac (1269699135867) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G004082P03LogValue.hi = N3.frac (9919524499) (8589934592) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269699135867 : Int) * 1099511627776 = (1269699135867 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G004082P03LogPositive.lo = q11EdgeS000G004082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9919524499 : Int) * 8589934592 = (9919524499 : Int) * 8589934592 := rfl
  have hBridge20 : q11EdgeS000G004082P03LogPositive.hi = q11EdgeS000G004082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G004082P03AtanMagnitude : Rat := ((7422461522156130293 : Rat) / 32932776250000000)
def q11EdgeS000G004082P03AtanReduced : Rat := ((32932776250000000 : Rat) / 7422461522156130293)
def q11EdgeS000G004082P03AtanRatio : Rat := ((32932776250000000 : Rat) / 7422461522156130293)
def q11EdgeS000G004082P03AtanDown : Rat := ((4878431543 : Rat) / 1099511627776)
def q11EdgeS000G004082P03AtanUp : Rat := ((609803943 : Rat) / 137438953472)
def q11EdgeS000G004082P03AtanIndex : Nat := 0
theorem q11EdgeS000G004082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G004082P03AtanArgument = q11EdgeS000G004082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G004082P03AtanArgument = N3.frac (7422461522156130293) (32932776250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32932776250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32932776249999999 rfl
  have hInt5 : (0 : Int) * 32932776250000000 ≤ (7422461522156130293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7422461522156130293 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G004082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G004082P03AtanMagnitude = N3.frac (7422461522156130293) (32932776250000000) := rfl
  have hInt8 : (32932776250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32932776250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7422461522156130293 : Int) * 32932776250000000 = (7422461522156130293 : Int) * 32932776250000000 := rfl
  have hBridge11 : q11EdgeS000G004082P03AtanArgument = q11EdgeS000G004082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G004082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G004082P03AtanMagnitude = q11EdgeS000G004082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G004082P03AtanMagnitude = N3.frac (7422461522156130293) (32932776250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32932776250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32932776249999999 rfl
  have hInt5 : (1 : Int) * 32932776250000000 < (7422461522156130293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7389528745906130292 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G004082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32932776250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7422461522156130293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7422461522156130293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32932776250000000 * (7422461522156130293 : Int) = (32932776250000000 : Int) * 1 * (7422461522156130293 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G004082P03AtanMagnitude) = N3.frac (32932776250000000) (7422461522156130293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G004082P03AtanReduced = N3.frac (32932776250000000) (7422461522156130293) := rfl
  have hInt14 : (7422461522156130293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7422461522156130293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32932776250000000 : Int) * 7422461522156130293 = (32932776250000000 : Int) * 7422461522156130293 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G004082P03AtanMagnitude) = q11EdgeS000G004082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G004082P03AtanIndex_exact : atIdx q11EdgeS000G004082P03AtanReduced = q11EdgeS000G004082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G004082P03AtanReduced = N3.frac (32932776250000000) (7422461522156130293) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7422461522156130293 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7422461522156130292 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32932776250000000 : Int) * 8 < (1 : Int) * 7422461522156130293 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7158999312156130292 rfl
  have hBridge13 : q11EdgeS000G004082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G004082P03AtanIndex]
theorem q11EdgeS000G004082P03AtanRatio_exact : (q11EdgeS000G004082P03AtanReduced - (q11EdgeS000G004082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G004082P03AtanReduced * ((q11EdgeS000G004082P03AtanIndex : Rat) / 4)) = q11EdgeS000G004082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G004082P03AtanReduced = N3.frac (32932776250000000) (7422461522156130293) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G004082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G004082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G004082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G004082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7422461522156130293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7422461522156130293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32932776250000000 : Int) * 1 - (0 : Int) * 7422461522156130293) * (7422461522156130293 : Int) = (32932776250000000 : Int) * 7422461522156130293 * 1 := rfl
  have hBridge16 : (q11EdgeS000G004082P03AtanReduced - ((q11EdgeS000G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (32932776250000000) (7422461522156130293) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7422461522156130293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32932776250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7422461522156130293 * 1 := rfl
  have hBridge22 : (q11EdgeS000G004082P03AtanReduced * ((q11EdgeS000G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G004082P03AtanReduced * ((q11EdgeS000G004082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7422461522156130293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7422461522156130293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32932776250000000 : Int) * 1 * (7422461522156130293 : Int) = (32932776250000000 : Int) * 7422461522156130293 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P03AtanReduced - ((q11EdgeS000G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P03AtanReduced * ((q11EdgeS000G004082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32932776250000000) (7422461522156130293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G004082P03AtanRatio = N3.frac (32932776250000000) (7422461522156130293) := rfl
  have hInt35 : (7422461522156130293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7422461522156130293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32932776250000000 : Int) * 7422461522156130293 = (32932776250000000 : Int) * 7422461522156130293 := rfl
  have hBridge38 : ((q11EdgeS000G004082P03AtanReduced - ((q11EdgeS000G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G004082P03AtanReduced * ((q11EdgeS000G004082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G004082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G004082P03AtanDown_exact : rdn q11EdgeS000G004082P03AtanRatio = q11EdgeS000G004082P03AtanDown := by
  have hBridge1 : q11EdgeS000G004082P03AtanRatio = N3.frac (32932776250000000) (7422461522156130293) := rfl
  have hInt2 : 0 < (7422461522156130293 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4878431543 : Int) * 7422461522156130293 ≤ (32932776250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5430033727810967901 rfl
  have hInt4 : (32932776250000000 : Int) * 1099511627776 < ((4878431543 : Int)+1) * 7422461522156130293 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1992427794345162391 rfl
  have hBridge5 : (rdn q11EdgeS000G004082P03AtanRatio) = N3.frac (4878431543) 1099511627776 := root129_rdn_cert (4878431543 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4878431543 : Int) * 1099511627776 = (4878431543 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G004082P03AtanRatio) = q11EdgeS000G004082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G004082P03AtanUp_exact : rup q11EdgeS000G004082P03AtanRatio = q11EdgeS000G004082P03AtanUp := by
  have hBridge1 : q11EdgeS000G004082P03AtanRatio = N3.frac (32932776250000000) (7422461522156130293) := rfl
  have hInt2 : 0 < (7422461522156130293 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4878431544 : Int)-1) * 7422461522156130293 < (32932776250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5430033727810967900 rfl
  have hInt4 : (32932776250000000 : Int) * 1099511627776 ≤ (4878431544 : Int) * 7422461522156130293 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1992427794345162392 rfl
  have hBridge5 : (rup q11EdgeS000G004082P03AtanRatio) = N3.frac (4878431544) 1099511627776 := root129_rup_cert (4878431544 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G004082P03AtanUp = N3.frac (609803943) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4878431544 : Int) * 137438953472 = (609803943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G004082P03AtanRatio) = q11EdgeS000G004082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G004082P03AtanH0 : Rat := ((8947437114351380704302792020709148891402917005092511347960483938725928176822727288170718728978812622962133961401651128371733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G004082P03AtanH1 : Rat := ((2467035886691960266943367865533501907431049748079176873803236656559793904122909659283788798292680443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G004082P03AtanH2 : Rat := ((1224407798859456778982811259665539040008604851585827094924318847009085396213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G004082P03AtanH3 : Rat := ((144686446738292686774570578328724994665243426241439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G004082P03AtanH4 : Rat := ((13297969823912043285520295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G004082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G004082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G004082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G004082P03AtanP1 : Rat := ((23799094319737360849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G004082P03AtanP2 : Rat := ((566396890439755114546521534683638000801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G004082P03AtanP3 : Rat := ((13479733017981680250360932731914645975926706812198288040049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G004082P03AtanP4 : Rat := ((320805437499823958674871675895503670954209971606910626892272413607188076641601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G004082P03AtanP5 : Rat := ((7634878865342919308157915901377734946954345266500590906400946537791656270802338310859846982079249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G004082P03AtanP6 : Rat := ((181703202236065497655817878340560429544259411694521980040615834453525607033562321518855626404492392374402473827922401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G004082P03AtanH6_exact : hsum (-q11EdgeS000G004082P03AtanDown ^ 2) 6 0 = q11EdgeS000G004082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge8 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (-23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G004082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G004082P03AtanH5_exact : hsum (-q11EdgeS000G004082P03AtanDown ^ 2) 5 1 = q11EdgeS000G004082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge8 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (-23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23799094319737360849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH6)) = q11EdgeS000G004082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P03AtanDown ^ 2) 5 0 q11EdgeS000G004082P03AtanH6 q11EdgeS000G004082P03AtanH5 q11EdgeS000G004082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d2d2403a0843da22 : q11EdgeS000G004082P03AtanH4 = N3.frac (13297969823912043285520295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanH4_exact : hsum (-q11EdgeS000G004082P03AtanDown ^ 2) 4 2 = q11EdgeS000G004082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge8 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (-23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P03AtanH4 = N3.frac (13297969823912043285520295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2d2403a0843da22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23799094319737360849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-23799094319737360849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH5) = N3.frac (-23799094319737360849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-23799094319737360849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297969823912043285520295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH5)) = N3.frac (13297969823912043285520295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297969823912043285520295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297969823912043285520295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH5)) = q11EdgeS000G004082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P03AtanDown ^ 2) 4 1 q11EdgeS000G004082P03AtanH5 q11EdgeS000G004082P03AtanH4 q11EdgeS000G004082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4cf3b7b56495810a : q11EdgeS000G004082P03AtanH3 = N3.frac (144686446738292686774570578328724994665243426241439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanH3_exact : hsum (-q11EdgeS000G004082P03AtanDown ^ 2) 3 3 = q11EdgeS000G004082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge8 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (-23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P03AtanH3 = N3.frac (144686446738292686774570578328724994665243426241439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4cf3b7b56495810a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P03AtanH4 = N3.frac (13297969823912043285520295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2d2403a0843da22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-23799094319737360849 : Int) * (13297969823912043285520295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-316479638100303942031444312432040099127930455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH4) = N3.frac (-316479638100303942031444312432040099127930455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-316479638100303942031444312432040099127930455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686446738292686774570578328724994665243426241439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH4)) = N3.frac (144686446738292686774570578328724994665243426241439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686446738292686774570578328724994665243426241439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686446738292686774570578328724994665243426241439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH4)) = q11EdgeS000G004082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P03AtanDown ^ 2) 3 2 q11EdgeS000G004082P03AtanH4 q11EdgeS000G004082P03AtanH3 q11EdgeS000G004082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b23924d264c815fd : q11EdgeS000G004082P03AtanH2 = N3.frac (1224407798859456778982811259665539040008604851585827094924318847009085396213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanH2_exact : hsum (-q11EdgeS000G004082P03AtanDown ^ 2) 2 4 = q11EdgeS000G004082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge8 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (-23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P03AtanH2 = N3.frac (1224407798859456778982811259665539040008604851585827094924318847009085396213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b23924d264c815fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P03AtanH3 = N3.frac (144686446738292686774570578328724994665243426241439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4cf3b7b56495810a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23799094319737360849 : Int) * (144686446738292686774570578328724994665243426241439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3443406392712283682781669860698291968297789795368610790850097340021711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH3) = N3.frac (-3443406392712283682781669860698291968297789795368610790850097340021711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3443406392712283682781669860698291968297789795368610790850097340021711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224407798859456778982811259665539040008604851585827094924318847009085396213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH3)) = N3.frac (1224407798859456778982811259665539040008604851585827094924318847009085396213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224407798859456778982811259665539040008604851585827094924318847009085396213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224407798859456778982811259665539040008604851585827094924318847009085396213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH3)) = q11EdgeS000G004082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P03AtanDown ^ 2) 2 3 q11EdgeS000G004082P03AtanH3 q11EdgeS000G004082P03AtanH2 q11EdgeS000G004082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ec835d859ddadf4 : q11EdgeS000G004082P03AtanH1 = N3.frac (2467035886691960266943367865533501907431049748079176873803236656559793904122909659283788798292680443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanH1_exact : hsum (-q11EdgeS000G004082P03AtanDown ^ 2) 1 5 = q11EdgeS000G004082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge8 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (-23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P03AtanH1 = N3.frac (2467035886691960266943367865533501907431049748079176873803236656559793904122909659283788798292680443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ec835d859ddadf4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P03AtanH2 = N3.frac (1224407798859456778982811259665539040008604851585827094924318847009085396213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b23924d264c815fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23799094319737360849 : Int) * (1224407798859456778982811259665539040008604851585827094924318847009085396213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-29139796690878222882205092330784935073975242757075485596400474869879153730175992732412119064837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH2) = N3.frac (-29139796690878222882205092330784935073975242757075485596400474869879153730175992732412119064837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-29139796690878222882205092330784935073975242757075485596400474869879153730175992732412119064837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467035886691960266943367865533501907431049748079176873803236656559793904122909659283788798292680443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH2)) = N3.frac (2467035886691960266943367865533501907431049748079176873803236656559793904122909659283788798292680443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467035886691960266943367865533501907431049748079176873803236656559793904122909659283788798292680443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467035886691960266943367865533501907431049748079176873803236656559793904122909659283788798292680443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH2)) = q11EdgeS000G004082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P03AtanDown ^ 2) 1 4 q11EdgeS000G004082P03AtanH2 q11EdgeS000G004082P03AtanH1 q11EdgeS000G004082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f49d199be0faec04 : q11EdgeS000G004082P03AtanH0 = N3.frac (8947437114351380704302792020709148891402917005092511347960483938725928176822727288170718728978812622962133961401651128371733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanH0_exact : hsum (-q11EdgeS000G004082P03AtanDown ^ 2) 0 6 = q11EdgeS000G004082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge8 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (-23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G004082P03AtanH0 = N3.frac (8947437114351380704302792020709148891402917005092511347960483938725928176822727288170718728978812622962133961401651128371733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f49d199be0faec04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G004082P03AtanH1 = N3.frac (2467035886691960266943367865533501907431049748079176873803236656559793904122909659283788798292680443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ec835d859ddadf4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23799094319737360849 : Int) * (2467035886691960266943367865533501907431049748079176873803236656559793904122909659283788798292680443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-58713219757558854967910281287253149513567060748123997750731687415833465627451221002420136864962963270529483918936176107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH1) = N3.frac (-58713219757558854967910281287253149513567060748123997750731687415833465627451221002420136864962963270529483918936176107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-58713219757558854967910281287253149513567060748123997750731687415833465627451221002420136864962963270529483918936176107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947437114351380704302792020709148891402917005092511347960483938725928176822727288170718728978812622962133961401651128371733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH1)) = N3.frac (8947437114351380704302792020709148891402917005092511347960483938725928176822727288170718728978812622962133961401651128371733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947437114351380704302792020709148891402917005092511347960483938725928176822727288170718728978812622962133961401651128371733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947437114351380704302792020709148891402917005092511347960483938725928176822727288170718728978812622962133961401651128371733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G004082P03AtanDown ^ 2)) * q11EdgeS000G004082P03AtanH1)) = q11EdgeS000G004082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G004082P03AtanDown ^ 2) 0 5 q11EdgeS000G004082P03AtanH1 q11EdgeS000G004082P03AtanH0 q11EdgeS000G004082P03AtanH1_exact hBridge33
theorem q11EdgeS000G004082P03AtanP0_exact : (q11EdgeS000G004082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G004082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G004082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G004082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f19129ba1138b6f8 : q11EdgeS000G004082P03AtanP1 = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanP1_exact : (q11EdgeS000G004082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G004082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G004082P03AtanP1 = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f19129ba1138b6f8
  have hBridge2 : q11EdgeS000G004082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge10 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23799094319737360849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P03AtanP0 * (q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23799094319737360849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (23799094319737360849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P03AtanP0 * (q11EdgeS000G004082P03AtanDown ^ 2)) = q11EdgeS000G004082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03AtanDown ^ 2) 0 q11EdgeS000G004082P03AtanP0 q11EdgeS000G004082P03AtanP1 q11EdgeS000G004082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a84a1683483fe33d : q11EdgeS000G004082P03AtanP2 = N3.frac (566396890439755114546521534683638000801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanP2_exact : (q11EdgeS000G004082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G004082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G004082P03AtanP2 = N3.frac (566396890439755114546521534683638000801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a84a1683483fe33d
  have hBridge2 : q11EdgeS000G004082P03AtanP1 = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f19129ba1138b6f8
  have hBridge3 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge10 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23799094319737360849 : Int) * (23799094319737360849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (566396890439755114546521534683638000801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P03AtanP1 * (q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (566396890439755114546521534683638000801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (566396890439755114546521534683638000801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (566396890439755114546521534683638000801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P03AtanP1 * (q11EdgeS000G004082P03AtanDown ^ 2)) = q11EdgeS000G004082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03AtanDown ^ 2) 1 q11EdgeS000G004082P03AtanP1 q11EdgeS000G004082P03AtanP2 q11EdgeS000G004082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb5255937435e438 : q11EdgeS000G004082P03AtanP3 = N3.frac (13479733017981680250360932731914645975926706812198288040049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanP3_exact : (q11EdgeS000G004082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G004082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G004082P03AtanP3 = N3.frac (13479733017981680250360932731914645975926706812198288040049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb5255937435e438
  have hBridge2 : q11EdgeS000G004082P03AtanP2 = N3.frac (566396890439755114546521534683638000801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a84a1683483fe33d
  have hBridge3 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge10 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (566396890439755114546521534683638000801 : Int) * (23799094319737360849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (13479733017981680250360932731914645975926706812198288040049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P03AtanP2 * (q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (13479733017981680250360932731914645975926706812198288040049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13479733017981680250360932731914645975926706812198288040049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (13479733017981680250360932731914645975926706812198288040049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P03AtanP2 * (q11EdgeS000G004082P03AtanDown ^ 2)) = q11EdgeS000G004082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03AtanDown ^ 2) 2 q11EdgeS000G004082P03AtanP2 q11EdgeS000G004082P03AtanP3 q11EdgeS000G004082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f926e202eae75477 : q11EdgeS000G004082P03AtanP4 = N3.frac (320805437499823958674871675895503670954209971606910626892272413607188076641601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanP4_exact : (q11EdgeS000G004082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G004082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G004082P03AtanP4 = N3.frac (320805437499823958674871675895503670954209971606910626892272413607188076641601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f926e202eae75477
  have hBridge2 : q11EdgeS000G004082P03AtanP3 = N3.frac (13479733017981680250360932731914645975926706812198288040049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb5255937435e438
  have hBridge3 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge10 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13479733017981680250360932731914645975926706812198288040049 : Int) * (23799094319737360849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (320805437499823958674871675895503670954209971606910626892272413607188076641601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P03AtanP3 * (q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (320805437499823958674871675895503670954209971606910626892272413607188076641601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320805437499823958674871675895503670954209971606910626892272413607188076641601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (320805437499823958674871675895503670954209971606910626892272413607188076641601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P03AtanP3 * (q11EdgeS000G004082P03AtanDown ^ 2)) = q11EdgeS000G004082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03AtanDown ^ 2) 3 q11EdgeS000G004082P03AtanP3 q11EdgeS000G004082P03AtanP4 q11EdgeS000G004082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4f397556174aec51 : q11EdgeS000G004082P03AtanP5 = N3.frac (7634878865342919308157915901377734946954345266500590906400946537791656270802338310859846982079249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanP5_exact : (q11EdgeS000G004082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G004082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G004082P03AtanP5 = N3.frac (7634878865342919308157915901377734946954345266500590906400946537791656270802338310859846982079249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4f397556174aec51
  have hBridge2 : q11EdgeS000G004082P03AtanP4 = N3.frac (320805437499823958674871675895503670954209971606910626892272413607188076641601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f926e202eae75477
  have hBridge3 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge10 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320805437499823958674871675895503670954209971606910626892272413607188076641601 : Int) * (23799094319737360849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7634878865342919308157915901377734946954345266500590906400946537791656270802338310859846982079249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P03AtanP4 * (q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (7634878865342919308157915901377734946954345266500590906400946537791656270802338310859846982079249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7634878865342919308157915901377734946954345266500590906400946537791656270802338310859846982079249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7634878865342919308157915901377734946954345266500590906400946537791656270802338310859846982079249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P03AtanP4 * (q11EdgeS000G004082P03AtanDown ^ 2)) = q11EdgeS000G004082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03AtanDown ^ 2) 4 q11EdgeS000G004082P03AtanP4 q11EdgeS000G004082P03AtanP5 q11EdgeS000G004082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1d985bf63a73847a : q11EdgeS000G004082P03AtanP6 = N3.frac (181703202236065497655817878340560429544259411694521980040615834453525607033562321518855626404492392374402473827922401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanP6_exact : (q11EdgeS000G004082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G004082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G004082P03AtanP6 = N3.frac (181703202236065497655817878340560429544259411694521980040615834453525607033562321518855626404492392374402473827922401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d985bf63a73847a
  have hBridge2 : q11EdgeS000G004082P03AtanP5 = N3.frac (7634878865342919308157915901377734946954345266500590906400946537791656270802338310859846982079249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4f397556174aec51
  have hBridge3 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4878431543 : Int) * (4878431543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23799094319737360849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G004082P03AtanDown ^ 2) = (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanDown) := pow_two q11EdgeS000G004082P03AtanDown
  have hBridge10 : (q11EdgeS000G004082P03AtanDown ^ 2) = N3.frac (23799094319737360849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7634878865342919308157915901377734946954345266500590906400946537791656270802338310859846982079249 : Int) * (23799094319737360849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (181703202236065497655817878340560429544259411694521980040615834453525607033562321518855626404492392374402473827922401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G004082P03AtanP5 * (q11EdgeS000G004082P03AtanDown ^ 2)) = N3.frac (181703202236065497655817878340560429544259411694521980040615834453525607033562321518855626404492392374402473827922401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181703202236065497655817878340560429544259411694521980040615834453525607033562321518855626404492392374402473827922401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (181703202236065497655817878340560429544259411694521980040615834453525607033562321518855626404492392374402473827922401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G004082P03AtanP5 * (q11EdgeS000G004082P03AtanDown ^ 2)) = q11EdgeS000G004082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G004082P03AtanDown ^ 2) 5 q11EdgeS000G004082P03AtanP5 q11EdgeS000G004082P03AtanP6 q11EdgeS000G004082P03AtanP5_exact hBridge19
def q11EdgeS000G004082P03AtanSeries : QI := ⟨((685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977 : Rat) / (45045 * 2 ^ 520)), ((685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G004082P03AtanShifted : QI := ⟨((685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977 : Rat) / (45045 * 2 ^ 520)), ((685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G004082P03AtanPositive : QI := ⟨((4619190251569382439453851429783511016272311187919655506653774689616452728277243640983537155825836728195854368788113307509193909898196279146544500663281162931482342375384280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4619190251572064537160112986343458702855122019242648355413760731617101952962261306417216458691527629281141429759971006586371900025501651743481443050860874198920343870000468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G004082P03AtanValue : QI := ⟨((861115213323 : Rat) / 549755813888), ((215278803331 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_0a261cf08a0c9ba5 : q11EdgeS000G004082P03AtanSeries.lo = N3.frac (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_403d24538475ef5b : q11EdgeS000G004082P03AtanSeries.hi = N3.frac (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanSeries_exact : atser q11EdgeS000G004082P03AtanRatio = q11EdgeS000G004082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G004082P03AtanRatio q11EdgeS000G004082P03AtanDown q11EdgeS000G004082P03AtanUp q11EdgeS000G004082P03AtanH0 q11EdgeS000G004082P03AtanP6 q11EdgeS000G004082P03AtanSeries
    q11EdgeS000G004082P03AtanDown_exact q11EdgeS000G004082P03AtanUp_exact q11EdgeS000G004082P03AtanH0_exact q11EdgeS000G004082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P03AtanDown = N3.frac (4878431543) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G004082P03AtanUp = N3.frac (609803943) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G004082P03AtanH0 = N3.frac (8947437114351380704302792020709148891402917005092511347960483938725928176822727288170718728978812622962133961401651128371733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f49d199be0faec04
  have hBridge7 : q11EdgeS000G004082P03AtanP6 = N3.frac (181703202236065497655817878340560429544259411694521980040615834453525607033562321518855626404492392374402473827922401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d985bf63a73847a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4878431543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4878431543 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G004082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4878431543 : Int) * (8947437114351380704302792020709148891402917005092511347960483938725928176822727288170718728978812622962133961401651128371733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (43649459447660673613472296416796221180503471839854398992975873564225447249764474321898885016431107678545040411893359356930204496774019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanH0) = N3.frac (43649459447660673613472296416796221180503471839854398992975873564225447249764474321898885016431107678545040411893359356930204496774019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4878431543 : Int) * (181703202236065497655817878340560429544259411694521980040615834453525607033562321518855626404492392374402473827922401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (886426633252530055978134495159926495786344228585179107736956707943345488910753088953892957114699363862817694099368595194694743 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanP6) = N3.frac (886426633252530055978134495159926495786344228585179107736956707943345488910753088953892957114699363862817694099368595194694743) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (886426633252530055978134495159926495786344228585179107736956707943345488910753088953892957114699363862817694099368595194694743 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (886426633252530055978134495159926495786344228585179107736956707943345488910753088953892957114699363862817694099368595194694743 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanP6) / (13 : Rat)) = N3.frac (886426633252530055978134495159926495786344228585179107736956707943345488910753088953892957114699363862817694099368595194694743) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((43649459447660673613472296416796221180503471839854398992975873564225447249764474321898885016431107678545040411893359356930204496774019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (886426633252530055978134495159926495786344228585179107736956707943345488910753088953892957114699363862817694099368595194694743 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanH0) - ((q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanP6) / (13 : Rat))) = N3.frac (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((43649459447660673613472296416796221180503471839854398992975873564225447249764474321898885016431107678545040411893359356930204496774019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (886426633252530055978134495159926495786344228585179107736956707943345488910753088953892957114699363862817694099368595194694743 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (685996461000483083346285807429554106578587437570357993051626337277134525115500926484406724433622951077631868816118682392615673700161882553166590875824160621967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanH0) + ((q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanP6) / (13 : Rat))) = N3.frac (685996461000483083346285807429554106578587437570357993051626337277134525115500926484406724433622951077631868816118682392615673700161882553166590875824160621967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((609803943 : Int) * 1099511627776 - (4878431543 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G004082P03AtanUp - q11EdgeS000G004082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((685996461000483083346285807429554106578587437570357993051626337277134525115500926484406724433622951077631868816118682392615673700161882553166590875824160621967 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanH0) + ((q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P03AtanUp - q11EdgeS000G004082P03AtanDown)) = N3.frac (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G004082P03AtanSeries.lo = N3.frac (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a261cf08a0c9ba5
  have hBridge52 : q11EdgeS000G004082P03AtanSeries.hi = N3.frac (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_403d24538475ef5b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanH0) - ((q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanP6) / (13 : Rat))) = q11EdgeS000G004082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanH0) + ((q11EdgeS000G004082P03AtanDown * q11EdgeS000G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G004082P03AtanUp - q11EdgeS000G004082P03AtanDown)) = q11EdgeS000G004082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5f377413b12dcd18 : q11EdgeS000G004082P03AtanShifted.lo = N3.frac (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_028c69c1ddcde740 : q11EdgeS000G004082P03AtanShifted.hi = N3.frac (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanShifted_exact : atanS q11EdgeS000G004082P03AtanReduced = q11EdgeS000G004082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G004082P03AtanReduced q11EdgeS000G004082P03AtanRatio q11EdgeS000G004082P03AtanIndex q11EdgeS000G004082P03AtanSeries q11EdgeS000G004082P03AtanShifted
    q11EdgeS000G004082P03AtanIndex_exact q11EdgeS000G004082P03AtanRatio_exact q11EdgeS000G004082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P03AtanSeries.lo = N3.frac (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a261cf08a0c9ba5
  have hBridge5 : q11EdgeS000G004082P03AtanSeries.hi = N3.frac (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_403d24538475ef5b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G004082P03AtanSeries.lo) = N3.frac (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G004082P03AtanSeries.hi) = N3.frac (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G004082P03AtanShifted.lo = N3.frac (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f377413b12dcd18
  have hBridge17 : q11EdgeS000G004082P03AtanShifted.hi = N3.frac (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_028c69c1ddcde740
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G004082P03AtanSeries.lo) = q11EdgeS000G004082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G004082P03AtanSeries.hi) = q11EdgeS000G004082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G004082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_026c8ebed706fd56 : q11EdgeS000G004082P03AtanPositive.lo = N3.frac (4619190251569382439453851429783511016272311187919655506653774689616452728277243640983537155825836728195854368788113307509193909898196279146544500663281162931482342375384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dbff8f50983cc5ef : q11EdgeS000G004082P03AtanPositive.hi = N3.frac (4619190251572064537160112986343458702855122019242648355413760731617101952962261306417216458691527629281141429759971006586371900025501651743481443050860874198920343870000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G004082P03AtanPositive_exact : atanP q11EdgeS000G004082P03AtanMagnitude = q11EdgeS000G004082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G004082P03AtanMagnitude q11EdgeS000G004082P03AtanReduced q11EdgeS000G004082P03AtanShifted q11EdgeS000G004082P03AtanPositive
    q11EdgeS000G004082P03AtanReduced_exact q11EdgeS000G004082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P03AtanMagnitude = N3.frac (7422461522156130293) (32932776250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32932776250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32932776249999999 rfl
  have hInt7 : (1 : Int) * 32932776250000000 < (7422461522156130293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7389528745906130292 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G004082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G004082P03AtanShifted.lo = N3.frac (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f377413b12dcd18
  have hBridge24 : q11EdgeS000G004082P03AtanShifted.hi = N3.frac (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_028c69c1ddcde740
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (685996461141102246795269677492138153794620613812803596387969962767585250361825796459543066791942139490126864657013086504979435028487336617640131687446001599887 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4619190251569382439453851429783511016272311187919655506653774689616452728277243640983537155825836728195854368788113307509193909898196279146544500663281162931482342375384280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P03AtanShifted.hi) = N3.frac (4619190251569382439453851429783511016272311187919655506653774689616452728277243640983537155825836728195854368788113307509193909898196279146544500663281162931482342375384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (685996461000483083346285807423411170010147404282429521000168046661335159611405635267789614447575566839480349909668204199810807108592555933057966511124926052977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4619190251572064537160112986343458702855122019242648355413760731617101952962261306417216458691527629281141429759971006586371900025501651743481443050860874198920343870000468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P03AtanShifted.lo) = N3.frac (4619190251572064537160112986343458702855122019242648355413760731617101952962261306417216458691527629281141429759971006586371900025501651743481443050860874198920343870000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G004082P03AtanPositive.lo = N3.frac (4619190251569382439453851429783511016272311187919655506653774689616452728277243640983537155825836728195854368788113307509193909898196279146544500663281162931482342375384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_026c8ebed706fd56
  have hBridge46 : q11EdgeS000G004082P03AtanPositive.hi = N3.frac (4619190251572064537160112986343458702855122019242648355413760731617101952962261306417216458691527629281141429759971006586371900025501651743481443050860874198920343870000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbff8f50983cc5ef
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4619190251569382439453851429783511016272311187919655506653774689616452728277243640983537155825836728195854368788113307509193909898196279146544500663281162931482342375384280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4619190251569382439453851429783511016272311187919655506653774689616452728277243640983537155825836728195854368788113307509193909898196279146544500663281162931482342375384280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G004082P03AtanShifted.hi) = q11EdgeS000G004082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4619190251572064537160112986343458702855122019242648355413760731617101952962261306417216458691527629281141429759971006586371900025501651743481443050860874198920343870000468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4619190251572064537160112986343458702855122019242648355413760731617101952962261306417216458691527629281141429759971006586371900025501651743481443050860874198920343870000468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G004082P03AtanShifted.lo) = q11EdgeS000G004082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G004082P03AtanValue_exact : atanI q11EdgeS000G004082P03AtanArgument = q11EdgeS000G004082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G004082P03AtanArgument q11EdgeS000G004082P03AtanMagnitude q11EdgeS000G004082P03AtanPositive q11EdgeS000G004082P03AtanValue
    q11EdgeS000G004082P03AtanMagnitude_exact q11EdgeS000G004082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P03AtanArgument = N3.frac (7422461522156130293) (32932776250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32932776250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32932776249999999 rfl
  have hInt7 : (0 : Int) * 32932776250000000 ≤ (7422461522156130293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7422461522156130293 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G004082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G004082P03AtanPositive.lo = N3.frac (4619190251569382439453851429783511016272311187919655506653774689616452728277243640983537155825836728195854368788113307509193909898196279146544500663281162931482342375384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_026c8ebed706fd56
  have hBridge10 : q11EdgeS000G004082P03AtanPositive.hi = N3.frac (4619190251572064537160112986343458702855122019242648355413760731617101952962261306417216458691527629281141429759971006586371900025501651743481443050860874198920343870000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbff8f50983cc5ef
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722230426646 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4619190251569382439453851429783511016272311187919655506653774689616452728277243640983537155825836728195854368788113307509193909898196279146544500663281162931482342375384280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2804702743504837331785177486488161291947400729314541586766837359625646219926074415108063878578058594050268320639499109832842999036924684086185179391594215360112748749737951232 rfl
  have hInt13 : (4619190251569382439453851429783511016272311187919655506653774689616452728277243640983537155825836728195854368788113307509193909898196279146544500663281162931482342375384280557 : Int) * 1099511627776 < ((1722230426646 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 144294855148796878909705111383822784284572089965655482078659833892160717254896891386274147598348461126965493091019758139360827385263466515558491113674623039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G004082P03AtanPositive.lo) = N3.frac (1722230426646) 1099511627776 := root129_rdn_cert (1722230426646 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722230426648 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4619190251572064537160112986343458702855122019242648355413760731617101952962261306417216458691527629281141429759971006586371900025501651743481443050860874198920343870000468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2804702759717123081929866688687989385143062666133980693094672848323973483045202375230430007557832952271253745894925219214226861303058409680541729499170465465878453218101428223 rfl
  have hInt17 : (4619190251572064537160112986343458702855122019242648355413760731617101952962261306417216458691527629281141429759971006586371900025501651743481443050860874198920343870000468499 : Int) * 1099511627776 ≤ (1722230426648 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 144294838936511128765015909183994691088910153146216375750824345193833454135768931263908018618574102905980067835593648757976965119129740921201941006098372934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G004082P03AtanPositive.hi) = N3.frac (1722230426648) 1099511627776 := root129_rup_cert (1722230426648 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G004082P03AtanValue.lo = N3.frac (861115213323) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G004082P03AtanValue.hi = N3.frac (215278803331) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722230426646 : Int) * 549755813888 = (861115213323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G004082P03AtanPositive.lo) = q11EdgeS000G004082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722230426648 : Int) * 137438953472 = (215278803331 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G004082P03AtanPositive.hi) = q11EdgeS000G004082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G004082P03 : EV := ⟨⟨((-203530681253 : Rat) / 274877906944), ((-814122725007 : Rat) / 1099511627776)⟩, ⟨((1269699135867 : Rat) / 2199023255552), ((9919524499 : Rat) / 17179869184)⟩, ⟨((861115213323 : Rat) / 549755813888), ((215278803331 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G004082P03AtU_exact : edge q11EdgeS000G004082P03U q11EdgeS000G004082Y = q11EdgeS000G004082P03 := by
  refine q11Edge082_exact q11EdgeS000G004082P03U q11EdgeS000G004082Y q11EdgeS000G004082P03LogArgument q11EdgeS000G004082P03AtanArgument q11EdgeS000G004082P03LogValue q11EdgeS000G004082P03AtanValue q11EdgeS000G004082P03
    q11EdgeS000G004082P03LogArgument_exact q11EdgeS000G004082P03AtanArgument_exact q11EdgeS000G004082P03LogValue_exact q11EdgeS000G004082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G004082P03U = N3.frac (22267384566468390879) (12500148908064511250) := rfl
  have hBridge5 : q11EdgeS000G004082Y = N3.frac (79038663000000) (10000119126451609) := rfl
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
  have hInt17 : 0 < (12500148908064511250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500148908064511249 rfl
  have hInt18 : (0 : Int) * 12500148908064511250 ≤ (22267384566468390879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22267384566468390879 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G004082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10000119126451609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000119126451608 rfl
  have hInt22 : (0 : Int) * 10000119126451609 ≤ (79038663000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79038663000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G004082P03LogValue.lo = N3.frac (1269699135867) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G004082P03LogValue.hi = N3.frac (9919524499) (8589934592) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1269699135867 : Int) * (2199023255552 : Int) = (1269699135867 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.lo) = N3.frac (1269699135867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (9919524499 : Int) * (17179869184 : Int) = (9919524499 : Int) * 2 * 8589934592 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.hi) = N3.frac (9919524499) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G004082P03AtanValue.lo = N3.frac (861115213323) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G004082P03AtanValue.hi = N3.frac (215278803331) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1269699135867 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929324119685 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.lo) - (1 : Rat)) = N3.frac (-929324119685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12500148908064511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497623629339359895242145792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (22267384566468390879 : Int) * (-929324119685 : Int) * (5497623629339359895242145792000 : Int) = (-4138723511984118544601031670623 : Int) * 12500148908064511250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.lo) - (1 : Rat))) = N3.frac (-4138723511984118544601031670623) (5497623629339359895242145792000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79038663000000 : Int) * (861115213323 : Int) * (85900369208427498363158528 : Int) = (1063459299218901674203125 : Int) * 10000119126451609 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G004082Y * q11EdgeS000G004082P03AtanValue.lo) = N3.frac (1063459299218901674203125) (85900369208427498363158528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497623629339359895242145792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85900369208427498363158528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497623629339359895242145792000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4138723511984118544601031670623 : Int) * 85900369208427498363158528 + (1063459299218901674203125 : Int) * 5497623629339359895242145792000) * (5497623629339359895242145792000 : Int) = (-4070662116834108837452031670623 : Int) * 5497623629339359895242145792000 * 85900369208427498363158528 := rfl
  have hBridge57 : ((q11EdgeS000G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P03AtanValue.lo)) = N3.frac (-4070662116834108837452031670623) (5497623629339359895242145792000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((9919524499 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-7260344685 : Int) * 17179869184 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.hi) - (1 : Rat)) = N3.frac (-7260344685) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12500148908064511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42950184604213749181579264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (22267384566468390879 : Int) * (-7260344685 : Int) * (42950184604213749181579264000 : Int) = (-32333777437201962187770025623 : Int) * 12500148908064511250 * 17179869184 := rfl
  have hBridge67 : (q11EdgeS000G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.hi) - (1 : Rat))) = N3.frac (-32333777437201962187770025623) (42950184604213749181579264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10000119126451609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21475092302106874590789632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79038663000000 : Int) * (215278803331 : Int) * (21475092302106874590789632 : Int) = (265864824805034163328125 : Int) * 10000119126451609 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G004082Y * q11EdgeS000G004082P03AtanValue.hi) = N3.frac (265864824805034163328125) (21475092302106874590789632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42950184604213749181579264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21475092302106874590789632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42950184604213749181579264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32333777437201962187770025623 : Int) * 21475092302106874590789632 + (265864824805034163328125 : Int) * 42950184604213749181579264000) * (42950184604213749181579264000 : Int) = (-31802047787591893861113775623 : Int) * 42950184604213749181579264000 * 21475092302106874590789632 := rfl
  have hBridge77 : ((q11EdgeS000G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P03AtanValue.hi)) = N3.frac (-31802047787591893861113775623) (42950184604213749181579264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497623629339359895242145792000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-814122725012 : Int) * 5497623629339359895242145792000 ≤ (-4070662116834108837452031670623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1752211597092251288229539479552 rfl
  have hInt80 : (-4070662116834108837452031670623 : Int) * 1099511627776 < ((-814122725012 : Int)+1) * 5497623629339359895242145792000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3745412032247108607012606312447 rfl
  have hBridge81 : (rdn ((q11EdgeS000G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P03AtanValue.lo))) = N3.frac (-814122725012) 1099511627776 := root129_rdn_cert (-814122725012 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42950184604213749181579264000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-814122725007 : Int)-1) * 42950184604213749181579264000 < (-31802047787591893861113775623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33842728591711101045075607551 rfl
  have hInt84 : (-31802047787591893861113775623 : Int) * 1099511627776 ≤ (-814122725007 : Int) * 42950184604213749181579264000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9107456012502648136503656448 rfl
  have hBridge85 : (rup ((q11EdgeS000G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P03AtanValue.hi))) = N3.frac (-814122725007) 1099511627776 := root129_rup_cert (-814122725007 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G004082P03.g.lo = N3.frac (-203530681253) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-814122725012 : Int) * 274877906944 = (-203530681253 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P03AtanValue.lo))) = q11EdgeS000G004082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G004082P03.g.hi = N3.frac (-814122725007) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-814122725007 : Int) * 1099511627776 = (-814122725007 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G004082Y * q11EdgeS000G004082P03AtanValue.hi))) = q11EdgeS000G004082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G004082P03.l.lo = N3.frac (1269699135867) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269699135867 : Int) * 2199023255552 = (1269699135867 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.lo) = q11EdgeS000G004082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G004082P03.l.hi = N3.frac (9919524499) (17179869184) := rfl
  have hInt102 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (9919524499 : Int) * 17179869184 = (9919524499 : Int) * 17179869184 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G004082P03LogValue.hi) = q11EdgeS000G004082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G004082P03.a.lo = N3.frac (861115213323) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (861115213323 : Int) * 549755813888 = (861115213323 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G004082P03AtanValue.lo = q11EdgeS000G004082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G004082P03.a.hi = N3.frac (215278803331) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (215278803331 : Int) * 137438953472 = (215278803331 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G004082P03AtanValue.hi = q11EdgeS000G004082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G004082P03_exact : edge (q11EdgeS000G004082X - pinnedEdge 3) q11EdgeS000G004082Y = q11EdgeS000G004082P03 := by
  rw [q11EdgeS000G004082P03U_exact]
  exact q11EdgeS000G004082P03AtU_exact

end Li2Lean.P0.Q11Data
end
