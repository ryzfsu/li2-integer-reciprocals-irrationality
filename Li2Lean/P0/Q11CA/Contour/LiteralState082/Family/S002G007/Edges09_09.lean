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
def q11EdgeS002G007082F00U : Rat := ((3634975291448502974349 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082F00LogArgument : Rat := ((13250061614027658756749023539117899751973801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082F00AtanArgument : Rat := ((3634975291448502974349 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082F00U_exact : q11EdgeS002G007082X + frequencyEdge 0 = q11EdgeS002G007082F00U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 2 + (1 : Int) * 1255646916662387005000) * (1255646916662387005000 : Int) = (3634975291448502974349 : Int) * 1255646916662387005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G007082X + frequencyEdge 0) = N3.frac (3634975291448502974349) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082F00U = N3.frac (3634975291448502974349) (1255646916662387005000) := rfl
  have hInt9 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3634975291448502974349 : Int) * 1255646916662387005000 = (3634975291448502974349 : Int) * 1255646916662387005000 := rfl
  have hBridge12 : (q11EdgeS002G007082X + frequencyEdge 0) = q11EdgeS002G007082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082F00LogArgument_exact : q11EdgeS002G007082F00U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082F00LogArgument := by
  have hBridge1 : q11EdgeS002G007082F00U = N3.frac (3634975291448502974349) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3634975291448502974349 : Int) * (3634975291448502974349 : Int) * (1576649179323759456492209704392870025000000 : Int) = (13213045369441129140598398539117899751973801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082F00U * q11EdgeS002G007082F00U) = N3.frac (13213045369441129140598398539117899751973801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00U ^ 2) = (q11EdgeS002G007082F00U * q11EdgeS002G007082F00U) := pow_two q11EdgeS002G007082F00U
  have hBridge8 : (q11EdgeS002G007082F00U ^ 2) = N3.frac (13213045369441129140598398539117899751973801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13213045369441129140598398539117899751973801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (13250061614027658756749023539117899751973801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082F00U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (13250061614027658756749023539117899751973801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082F00LogArgument = N3.frac (13250061614027658756749023539117899751973801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13250061614027658756749023539117899751973801 : Int) * 1576649179323759456492209704392870025000000 = (13250061614027658756749023539117899751973801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082F00U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082F00AtanArgument_exact : q11EdgeS002G007082F00U / q11EdgeS002G007082Y = q11EdgeS002G007082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G007082F00U = N3.frac (3634975291448502974349) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3634975291448502974349 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (3634975291448502974349 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082F00U / q11EdgeS002G007082Y) = N3.frac (3634975291448502974349) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082F00AtanArgument = N3.frac (3634975291448502974349) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3634975291448502974349 : Int) * 192396061775000000000 = (3634975291448502974349 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082F00U / q11EdgeS002G007082Y) = q11EdgeS002G007082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082F00LogK : Int := 3
def q11EdgeS002G007082F00LogDown : Rat := ((1155028414407 : Rat) / 1099511627776)
def q11EdgeS002G007082F00LogUp : Rat := ((144378551801 : Rat) / 137438953472)
def q11EdgeS002G007082F00LogY : Rat := ((55516786631 : Rat) / 2254540042183)
theorem q11EdgeS002G007082F00LogK_exact : logRed q11EdgeS002G007082F00LogArgument = q11EdgeS002G007082F00LogK := by
  have hBridge1 : q11EdgeS002G007082F00LogArgument = N3.frac (13250061614027658756749023539117899751973801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (463856187875868854587833977672169237466201 : Int) * 13250061614027658756749023539117899751973801 + (-3898218544749051415453525731374836005290391 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082F00LogArgument.num = (13250061614027658756749023539117899751973801 : Int) ∧ q11EdgeS002G007082F00LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (463856187875868854587833977672169237466201) (-3898218544749051415453525731374836005290391) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13250061614027658756749023539117899751973801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13250061614027658756749023539117899751973801 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13250061614027658756749023539117899751973801 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576649179323759456492209704392870025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576649179323759456492209704392870025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576649179323759456492209704392870025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12613193434590075651937677635142960200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13250061614027658756749023539117899751973801 : Int) * 1 * (12613193434590075651937677635142960200000000 : Int) = (13250061614027658756749023539117899751973801 : Int) * 1576649179323759456492209704392870025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082F00LogArgument / pow2z (3 : Int)) = N3.frac (13250061614027658756749023539117899751973801) (12613193434590075651937677635142960200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12613193434590075651937677635142960200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12613193434590075651937677635142960199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13250061614027658756749023539117899751973801 : Int) * 3 ≤ (4 : Int) * 12613193434590075651937677635142960200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10702588896277326337503639923218141544078597 rfl
  have hBridge42 : (q11EdgeS002G007082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12613193434590075651937677635142960200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12613193434590075651937677635142960199999999 rfl
  have hInt45 : (2 : Int) * 12613193434590075651937677635142960200000000 ≤ (13250061614027658756749023539117899751973801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14523797972902824966371715347067778855921403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G007082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G007082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13250061614027658756749023539117899751973801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G007082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G007082F00LogDown_exact : rdn (q11EdgeS002G007082F00LogArgument / pow2z q11EdgeS002G007082F00LogK) = q11EdgeS002G007082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G007082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F00LogArgument = N3.frac (13250061614027658756749023539117899751973801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12613193434590075651937677635142960200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13250061614027658756749023539117899751973801 : Int) * 1 * (12613193434590075651937677635142960200000000 : Int) = (13250061614027658756749023539117899751973801 : Int) * 1576649179323759456492209704392870025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F00LogArgument / pow2z q11EdgeS002G007082F00LogK) = N3.frac (13250061614027658756749023539117899751973801) (12613193434590075651937677635142960200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12613193434590075651937677635142960200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1155028414407 : Int) * 12613193434590075651937677635142960200000000 ≤ (13250061614027658756749023539117899751973801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8487366843626681292983586896793005015896576 rfl
  have hInt18 : (13250061614027658756749023539117899751973801 : Int) * 1099511627776 < ((1155028414407 : Int)+1) * 12613193434590075651937677635142960200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4125826590963394358954090738349955184103423 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082F00LogArgument / pow2z q11EdgeS002G007082F00LogK)) = N3.frac (1155028414407) 1099511627776 := root129_rdn_cert (1155028414407 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082F00LogDown = N3.frac (1155028414407) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155028414407 : Int) * 1099511627776 = (1155028414407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082F00LogArgument / pow2z q11EdgeS002G007082F00LogK)) = q11EdgeS002G007082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082F00LogUp_exact : rup (q11EdgeS002G007082F00LogArgument / pow2z q11EdgeS002G007082F00LogK) = q11EdgeS002G007082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G007082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F00LogArgument = N3.frac (13250061614027658756749023539117899751973801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12613193434590075651937677635142960200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13250061614027658756749023539117899751973801 : Int) * 1 * (12613193434590075651937677635142960200000000 : Int) = (13250061614027658756749023539117899751973801 : Int) * 1576649179323759456492209704392870025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F00LogArgument / pow2z q11EdgeS002G007082F00LogK) = N3.frac (13250061614027658756749023539117899751973801) (12613193434590075651937677635142960200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12613193434590075651937677635142960200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1155028414408 : Int)-1) * 12613193434590075651937677635142960200000000 < (13250061614027658756749023539117899751973801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8487366843626681292983586896793005015896575 rfl
  have hInt18 : (13250061614027658756749023539117899751973801 : Int) * 1099511627776 ≤ (1155028414408 : Int) * 12613193434590075651937677635142960200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4125826590963394358954090738349955184103424 rfl
  have hBridge19 : (rup (q11EdgeS002G007082F00LogArgument / pow2z q11EdgeS002G007082F00LogK)) = N3.frac (1155028414408) 1099511627776 := root129_rup_cert (1155028414408 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082F00LogUp = N3.frac (144378551801) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155028414408 : Int) * 137438953472 = (144378551801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082F00LogArgument / pow2z q11EdgeS002G007082F00LogK)) = q11EdgeS002G007082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082F00LogY_exact : logCoordinate q11EdgeS002G007082F00LogDown = q11EdgeS002G007082F00LogY := by
  have hBridge1 : q11EdgeS002G007082F00LogDown = N3.frac (1155028414407) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1155028414407 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (55516786631 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082F00LogDown - (1 : Rat)) = N3.frac (55516786631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1155028414407 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2254540042183 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082F00LogDown + (1 : Rat)) = N3.frac (2254540042183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55516786631 : Int) * 1099511627776 * (2254540042183 : Int) = (55516786631 : Int) * 1099511627776 * (2254540042183 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082F00LogDown - (1 : Rat)) / (q11EdgeS002G007082F00LogDown + (1 : Rat))) = N3.frac (55516786631) (2254540042183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082F00LogDown = ((q11EdgeS002G007082F00LogDown - (1 : Rat)) / (q11EdgeS002G007082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082F00LogDown = N3.frac (55516786631) (2254540042183) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt23 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55516786631 : Int) * 2254540042183 = (55516786631 : Int) * 2254540042183 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082F00LogDown = q11EdgeS002G007082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082F00LogH0 : Rat := ((11759004941334803352184495629951586724355569589913013488130824781667474240672544485390539836551782269966002884079622258927027372 : Rat) / 11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785)
def q11EdgeS002G007082F00LogH1 : Rat := ((771265051720645101040644682844993745737832025377127817871358676493978900497180190363326611514349112867 : Rat) / 2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065)
def q11EdgeS002G007082F00LogH2 : Rat := ((91047725541572446935179636493283500592008208849772367467202516465045588925792 : Rat) / 455041448766543678819854411332288685057037320575102308821286043264668575010585)
def q11EdgeS002G007082F00LogH3 : Rat := ((2559009394816017470937724930269922011051942590933135 : Rat) / 17904617475534806470863434167348829915147534907080853)
def q11EdgeS002G007082F00LogH4 : Rat := ((55940197842252245436431828 : Rat) / 503212129378845818521143411)
def q11EdgeS002G007082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082F00LogP1 : Rat := ((3082113597831980330161 : Rat) / 5082950801806523419405489)
def q11EdgeS002G007082F00LogP2 : Rat := ((9499424229940794185743725868008806566285921 : Rat) / 25836388853585579323035258538742900310458203329121)
def q11EdgeS002G007082F00LogP3 : Rat := ((29278304590675110372024826183368184240692962098441982285105963281 : Rat) / 131325093439117944825354808465306979814440785158759685085508237594420945169)
def q11EdgeS002G007082F00LogP4 : Rat := ((90239060700386250606997645490523026331568198637408493814649039819418604320396322818241 : Rat) / 667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641)
def q11EdgeS002G007082F00LogP5 : Rat := ((278127036040245929662602819193561541850270355597064598188659352419761939497957977228451099407567485173266801 : Rat) / 3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449)
def q11EdgeS002G007082F00LogP6 : Rat := ((857219119704347242308477926091337279840271520465798000641365239977608735821901628034958293213492856155372936087136182386920284961 : Rat) / 17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561)
theorem q11EdgeS002G007082F00LogH6_exact : hsum (q11EdgeS002G007082F00LogY ^ 2) 6 0 = q11EdgeS002G007082F00LogH6 := by
  have hBridge1 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt2 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge6 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge8 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082F00LogH5_exact : hsum (q11EdgeS002G007082F00LogY ^ 2) 5 1 = q11EdgeS002G007082F00LogH5 := by
  have hBridge1 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt2 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge6 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge8 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3082113597831980330161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5082950801806523419405489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH6)) = q11EdgeS002G007082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 5 0 q11EdgeS002G007082F00LogH6 q11EdgeS002G007082F00LogH5 q11EdgeS002G007082F00LogH6_exact hBridge32
theorem q11EdgeS002G007082F00LogH4_exact : hsum (q11EdgeS002G007082F00LogY ^ 2) 4 2 = q11EdgeS002G007082F00LogH4 := by
  have hBridge1 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt2 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge6 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge8 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F00LogH4 = N3.frac (55940197842252245436431828) (503212129378845818521143411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55912458819871757613460379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3082113597831980330161 : Int) * (1 : Int) * (55912458819871757613460379 : Int) = (3082113597831980330161 : Int) * 5082950801806523419405489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH5) = N3.frac (3082113597831980330161) (55912458819871757613460379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55912458819871757613460379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (503212129378845818521143411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55912458819871757613460379 + (3082113597831980330161 : Int) * 9) * (503212129378845818521143411 : Int) = (55940197842252245436431828 : Int) * 9 * 55912458819871757613460379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH5)) = N3.frac (55940197842252245436431828) (503212129378845818521143411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503212129378845818521143411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (503212129378845818521143411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55940197842252245436431828 : Int) * 503212129378845818521143411 = (55940197842252245436431828 : Int) * 503212129378845818521143411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH5)) = q11EdgeS002G007082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 4 1 q11EdgeS002G007082F00LogH5 q11EdgeS002G007082F00LogH4 q11EdgeS002G007082F00LogH5_exact hBridge32
theorem q11EdgeS002G007082F00LogH3_exact : hsum (q11EdgeS002G007082F00LogY ^ 2) 3 3 = q11EdgeS002G007082F00LogH3 := by
  have hBridge1 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt2 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge6 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge8 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F00LogH3 = N3.frac (2559009394816017470937724930269922011051942590933135) (17904617475534806470863434167348829915147534907080853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F00LogH4 = N3.frac (55940197842252245436431828) (503212129378845818521143411) := rfl
  have hInt19 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (503212129378845818521143411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2557802496504972352980490595335547130735362129582979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3082113597831980330161 : Int) * (55940197842252245436431828 : Int) * (2557802496504972352980490595335547130735362129582979 : Int) = (172414044435016851033476419196411473797208764308 : Int) * 5082950801806523419405489 * 503212129378845818521143411 := rfl
  have hBridge23 : ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH4) = N3.frac (172414044435016851033476419196411473797208764308) (2557802496504972352980490595335547130735362129582979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2557802496504972352980490595335547130735362129582979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17904617475534806470863434167348829915147534907080853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2557802496504972352980490595335547130735362129582979 + (172414044435016851033476419196411473797208764308 : Int) * 7) * (17904617475534806470863434167348829915147534907080853 : Int) = (2559009394816017470937724930269922011051942590933135 : Int) * 7 * 2557802496504972352980490595335547130735362129582979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH4)) = N3.frac (2559009394816017470937724930269922011051942590933135) (17904617475534806470863434167348829915147534907080853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17904617475534806470863434167348829915147534907080853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17904617475534806470863434167348829915147534907080853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2559009394816017470937724930269922011051942590933135 : Int) * 17904617475534806470863434167348829915147534907080853 = (2559009394816017470937724930269922011051942590933135 : Int) * 17904617475534806470863434167348829915147534907080853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH4)) = q11EdgeS002G007082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 3 2 q11EdgeS002G007082F00LogH4 q11EdgeS002G007082F00LogH3 q11EdgeS002G007082F00LogH4_exact hBridge32
theorem q11EdgeS002G007082F00LogH2_exact : hsum (q11EdgeS002G007082F00LogY ^ 2) 2 4 = q11EdgeS002G007082F00LogH2 := by
  have hBridge1 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt2 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge6 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge8 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F00LogH2 = N3.frac (91047725541572446935179636493283500592008208849772367467202516465045588925792) (455041448766543678819854411332288685057037320575102308821286043264668575010585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F00LogH3 = N3.frac (2559009394816017470937724930269922011051942590933135) (17904617475534806470863434167348829915147534907080853) := rfl
  have hInt19 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17904617475534806470863434167348829915147534907080853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91008289753308735763970882266457737011407464115020461764257208652933715002117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3082113597831980330161 : Int) * (2559009394816017470937724930269922011051942590933135 : Int) * (91008289753308735763970882266457737011407464115020461764257208652933715002117 : Int) = (7887157652742234241750845365152716120148946950381140589061562422374784735 : Int) * 5082950801806523419405489 * 17904617475534806470863434167348829915147534907080853 := rfl
  have hBridge23 : ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH3) = N3.frac (7887157652742234241750845365152716120148946950381140589061562422374784735) (91008289753308735763970882266457737011407464115020461764257208652933715002117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91008289753308735763970882266457737011407464115020461764257208652933715002117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455041448766543678819854411332288685057037320575102308821286043264668575010585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91008289753308735763970882266457737011407464115020461764257208652933715002117 + (7887157652742234241750845365152716120148946950381140589061562422374784735 : Int) * 5) * (455041448766543678819854411332288685057037320575102308821286043264668575010585 : Int) = (91047725541572446935179636493283500592008208849772367467202516465045588925792 : Int) * 5 * 91008289753308735763970882266457737011407464115020461764257208652933715002117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH3)) = N3.frac (91047725541572446935179636493283500592008208849772367467202516465045588925792) (455041448766543678819854411332288685057037320575102308821286043264668575010585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455041448766543678819854411332288685057037320575102308821286043264668575010585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455041448766543678819854411332288685057037320575102308821286043264668575010585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91047725541572446935179636493283500592008208849772367467202516465045588925792 : Int) * 455041448766543678819854411332288685057037320575102308821286043264668575010585 = (91047725541572446935179636493283500592008208849772367467202516465045588925792 : Int) * 455041448766543678819854411332288685057037320575102308821286043264668575010585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH3)) = q11EdgeS002G007082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 2 3 q11EdgeS002G007082F00LogH3 q11EdgeS002G007082F00LogH2 q11EdgeS002G007082F00LogH3_exact hBridge32
theorem q11EdgeS002G007082F00LogH1_exact : hsum (q11EdgeS002G007082F00LogY ^ 2) 1 5 = q11EdgeS002G007082F00LogH1 := by
  have hBridge1 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt2 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge6 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge8 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F00LogH1 = N3.frac (771265051720645101040644682844993745737832025377127817871358676493978900497180190363326611514349112867) (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F00LogH2 = N3.frac (91047725541572446935179636493283500592008208849772367467202516465045588925792) (455041448766543678819854411332288685057037320575102308821286043264668575010585) := rfl
  have hInt19 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455041448766543678819854411332288685057037320575102308821286043264668575010585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3082113597831980330161 : Int) * (91047725541572446935179636493283500592008208849772367467202516465045588925792 : Int) * (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 : Int) = (280619432943354544215963692205697882885912021113011972682401183884591149840694814884221113488412512 : Int) * 5082950801806523419405489 * 455041448766543678819854411332288685057037320575102308821286043264668575010585 := rfl
  have hBridge23 : ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH2) = N3.frac (280619432943354544215963692205697882885912021113011972682401183884591149840694814884221113488412512) (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 + (280619432943354544215963692205697882885912021113011972682401183884591149840694814884221113488412512 : Int) * 3) * (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 : Int) = (771265051720645101040644682844993745737832025377127817871358676493978900497180190363326611514349112867 : Int) * 3 * 2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH2)) = N3.frac (771265051720645101040644682844993745737832025377127817871358676493978900497180190363326611514349112867) (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (771265051720645101040644682844993745737832025377127817871358676493978900497180190363326611514349112867 : Int) * 2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 = (771265051720645101040644682844993745737832025377127817871358676493978900497180190363326611514349112867 : Int) * 2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH2)) = q11EdgeS002G007082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 1 4 q11EdgeS002G007082F00LogH2 q11EdgeS002G007082F00LogH1 q11EdgeS002G007082F00LogH2_exact hBridge32
theorem q11EdgeS002G007082F00LogH0_exact : hsum (q11EdgeS002G007082F00LogY ^ 2) 0 6 = q11EdgeS002G007082F00LogH0 := by
  have hBridge1 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt2 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge6 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge8 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F00LogH0 = N3.frac (11759004941334803352184495629951586724355569589913013488130824781667474240672544485390539836551782269966002884079622258927027372) (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F00LogH1 = N3.frac (771265051720645101040644682844993745737832025377127817871358676493978900497180190363326611514349112867) (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065) := rfl
  have hInt19 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3082113597831980330161 : Int) * (771265051720645101040644682844993745737832025377127817871358676493978900497180190363326611514349112867 : Int) * (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 : Int) = (2377126503440785863900992878946010635032199912081836275289876306136527125748581680442069061328301466166253911711104113281587 : Int) * 5082950801806523419405489 * 2312953296863105239489286157458364143564838340068044417696028825930282928042018486645327171202582101065 := rfl
  have hBridge23 : ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH1) = N3.frac (2377126503440785863900992878946010635032199912081836275289876306136527125748581680442069061328301466166253911711104113281587) (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 + (2377126503440785863900992878946010635032199912081836275289876306136527125748581680442069061328301466166253911711104113281587 : Int) * 1) * (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 : Int) = (11759004941334803352184495629951586724355569589913013488130824781667474240672544485390539836551782269966002884079622258927027372 : Int) * 1 * 11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH1)) = N3.frac (11759004941334803352184495629951586724355569589913013488130824781667474240672544485390539836551782269966002884079622258927027372) (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11759004941334803352184495629951586724355569589913013488130824781667474240672544485390539836551782269966002884079622258927027372 : Int) * 11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 = (11759004941334803352184495629951586724355569589913013488130824781667474240672544485390539836551782269966002884079622258927027372 : Int) * 11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082F00LogY ^ 2) * q11EdgeS002G007082F00LogH1)) = q11EdgeS002G007082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 0 5 q11EdgeS002G007082F00LogH1 q11EdgeS002G007082F00LogH0 q11EdgeS002G007082F00LogH1_exact hBridge32
theorem q11EdgeS002G007082F00LogP0_exact : (q11EdgeS002G007082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082F00LogP0 := by
  have hBridge1 : q11EdgeS002G007082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082F00LogP1_exact : (q11EdgeS002G007082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082F00LogP1 := by
  have hBridge1 : q11EdgeS002G007082F00LogP1 = N3.frac (3082113597831980330161) (5082950801806523419405489) := rfl
  have hBridge2 : q11EdgeS002G007082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt4 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge8 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge10 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3082113597831980330161 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 1 * 5082950801806523419405489 := rfl
  have hBridge15 : (q11EdgeS002G007082F00LogP0 * (q11EdgeS002G007082F00LogY ^ 2)) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3082113597831980330161 : Int) * 5082950801806523419405489 = (3082113597831980330161 : Int) * 5082950801806523419405489 := rfl
  have hBridge19 : (q11EdgeS002G007082F00LogP0 * (q11EdgeS002G007082F00LogY ^ 2)) = q11EdgeS002G007082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 0 q11EdgeS002G007082F00LogP0 q11EdgeS002G007082F00LogP1 q11EdgeS002G007082F00LogP0_exact hBridge19
theorem q11EdgeS002G007082F00LogP2_exact : (q11EdgeS002G007082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082F00LogP2 := by
  have hBridge1 : q11EdgeS002G007082F00LogP2 = N3.frac (9499424229940794185743725868008806566285921) (25836388853585579323035258538742900310458203329121) := rfl
  have hBridge2 : q11EdgeS002G007082F00LogP1 = N3.frac (3082113597831980330161) (5082950801806523419405489) := rfl
  have hBridge3 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt4 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge8 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge10 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge9.trans hBridge8
  have hInt11 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25836388853585579323035258538742900310458203329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3082113597831980330161 : Int) * (3082113597831980330161 : Int) * (25836388853585579323035258538742900310458203329121 : Int) = (9499424229940794185743725868008806566285921 : Int) * 5082950801806523419405489 * 5082950801806523419405489 := rfl
  have hBridge15 : (q11EdgeS002G007082F00LogP1 * (q11EdgeS002G007082F00LogY ^ 2)) = N3.frac (9499424229940794185743725868008806566285921) (25836388853585579323035258538742900310458203329121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25836388853585579323035258538742900310458203329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25836388853585579323035258538742900310458203329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9499424229940794185743725868008806566285921 : Int) * 25836388853585579323035258538742900310458203329121 = (9499424229940794185743725868008806566285921 : Int) * 25836388853585579323035258538742900310458203329121 := rfl
  have hBridge19 : (q11EdgeS002G007082F00LogP1 * (q11EdgeS002G007082F00LogY ^ 2)) = q11EdgeS002G007082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 1 q11EdgeS002G007082F00LogP1 q11EdgeS002G007082F00LogP2 q11EdgeS002G007082F00LogP1_exact hBridge19
theorem q11EdgeS002G007082F00LogP3_exact : (q11EdgeS002G007082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082F00LogP3 := by
  have hBridge1 : q11EdgeS002G007082F00LogP3 = N3.frac (29278304590675110372024826183368184240692962098441982285105963281) (131325093439117944825354808465306979814440785158759685085508237594420945169) := rfl
  have hBridge2 : q11EdgeS002G007082F00LogP2 = N3.frac (9499424229940794185743725868008806566285921) (25836388853585579323035258538742900310458203329121) := rfl
  have hBridge3 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt4 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge8 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge10 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge9.trans hBridge8
  have hInt11 : (25836388853585579323035258538742900310458203329121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131325093439117944825354808465306979814440785158759685085508237594420945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9499424229940794185743725868008806566285921 : Int) * (3082113597831980330161 : Int) * (131325093439117944825354808465306979814440785158759685085508237594420945169 : Int) = (29278304590675110372024826183368184240692962098441982285105963281 : Int) * 25836388853585579323035258538742900310458203329121 * 5082950801806523419405489 := rfl
  have hBridge15 : (q11EdgeS002G007082F00LogP2 * (q11EdgeS002G007082F00LogY ^ 2)) = N3.frac (29278304590675110372024826183368184240692962098441982285105963281) (131325093439117944825354808465306979814440785158759685085508237594420945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131325093439117944825354808465306979814440785158759685085508237594420945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131325093439117944825354808465306979814440785158759685085508237594420945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29278304590675110372024826183368184240692962098441982285105963281 : Int) * 131325093439117944825354808465306979814440785158759685085508237594420945169 = (29278304590675110372024826183368184240692962098441982285105963281 : Int) * 131325093439117944825354808465306979814440785158759685085508237594420945169 := rfl
  have hBridge19 : (q11EdgeS002G007082F00LogP2 * (q11EdgeS002G007082F00LogY ^ 2)) = q11EdgeS002G007082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 2 q11EdgeS002G007082F00LogP2 q11EdgeS002G007082F00LogP3 q11EdgeS002G007082F00LogP2_exact hBridge19
theorem q11EdgeS002G007082F00LogP4_exact : (q11EdgeS002G007082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082F00LogP4 := by
  have hBridge1 : q11EdgeS002G007082F00LogP4 = N3.frac (90239060700386250606997645490523026331568198637408493814649039819418604320396322818241) (667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641) := rfl
  have hBridge2 : q11EdgeS002G007082F00LogP3 = N3.frac (29278304590675110372024826183368184240692962098441982285105963281) (131325093439117944825354808465306979814440785158759685085508237594420945169) := rfl
  have hBridge3 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt4 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge8 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge10 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge9.trans hBridge8
  have hInt11 : (131325093439117944825354808465306979814440785158759685085508237594420945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29278304590675110372024826183368184240692962098441982285105963281 : Int) * (3082113597831980330161 : Int) * (667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641 : Int) = (90239060700386250606997645490523026331568198637408493814649039819418604320396322818241 : Int) * 131325093439117944825354808465306979814440785158759685085508237594420945169 * 5082950801806523419405489 := rfl
  have hBridge15 : (q11EdgeS002G007082F00LogP3 * (q11EdgeS002G007082F00LogY ^ 2)) = N3.frac (90239060700386250606997645490523026331568198637408493814649039819418604320396322818241) (667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90239060700386250606997645490523026331568198637408493814649039819418604320396322818241 : Int) * 667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641 = (90239060700386250606997645490523026331568198637408493814649039819418604320396322818241 : Int) * 667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641 := rfl
  have hBridge19 : (q11EdgeS002G007082F00LogP3 * (q11EdgeS002G007082F00LogY ^ 2)) = q11EdgeS002G007082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 3 q11EdgeS002G007082F00LogP3 q11EdgeS002G007082F00LogP4 q11EdgeS002G007082F00LogP3_exact hBridge19
theorem q11EdgeS002G007082F00LogP5_exact : (q11EdgeS002G007082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082F00LogP5 := by
  have hBridge1 : q11EdgeS002G007082F00LogP5 = N3.frac (278127036040245929662602819193561541850270355597064598188659352419761939497957977228451099407567485173266801) (3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449) := rfl
  have hBridge2 : q11EdgeS002G007082F00LogP4 = N3.frac (90239060700386250606997645490523026331568198637408493814649039819418604320396322818241) (667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641) := rfl
  have hBridge3 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt4 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge8 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge10 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge9.trans hBridge8
  have hInt11 : (667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90239060700386250606997645490523026331568198637408493814649039819418604320396322818241 : Int) * (3082113597831980330161 : Int) * (3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449 : Int) = (278127036040245929662602819193561541850270355597064598188659352419761939497957977228451099407567485173266801 : Int) * 667518988993681165797773782816266708099520444464082083029156948320427973460899996145837567446632641 * 5082950801806523419405489 := rfl
  have hBridge15 : (q11EdgeS002G007082F00LogP4 * (q11EdgeS002G007082F00LogY ^ 2)) = N3.frac (278127036040245929662602819193561541850270355597064598188659352419761939497957977228451099407567485173266801) (3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278127036040245929662602819193561541850270355597064598188659352419761939497957977228451099407567485173266801 : Int) * 3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449 = (278127036040245929662602819193561541850270355597064598188659352419761939497957977228451099407567485173266801 : Int) * 3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449 := rfl
  have hBridge19 : (q11EdgeS002G007082F00LogP4 * (q11EdgeS002G007082F00LogY ^ 2)) = q11EdgeS002G007082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 4 q11EdgeS002G007082F00LogP4 q11EdgeS002G007082F00LogP5 q11EdgeS002G007082F00LogP4_exact hBridge19
theorem q11EdgeS002G007082F00LogP6_exact : (q11EdgeS002G007082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082F00LogP6 := by
  have hBridge1 : q11EdgeS002G007082F00LogP6 = N3.frac (857219119704347242308477926091337279840271520465798000641365239977608735821901628034958293213492856155372936087136182386920284961) (17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561) := rfl
  have hBridge2 : q11EdgeS002G007082F00LogP5 = N3.frac (278127036040245929662602819193561541850270355597064598188659352419761939497957977228451099407567485173266801) (3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449) := rfl
  have hBridge3 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hInt4 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge8 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge10 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge9.trans hBridge8
  have hInt11 : (3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (278127036040245929662602819193561541850270355597064598188659352419761939497957977228451099407567485173266801 : Int) * (3082113597831980330161 : Int) * (17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561 : Int) = (857219119704347242308477926091337279840271520465798000641365239977608735821901628034958293213492856155372936087136182386920284961 : Int) * 3392966180326511563151686763945928055907802998557267431992939366626648690778296076106810322508067523376576228042687201966449 * 5082950801806523419405489 := rfl
  have hBridge15 : (q11EdgeS002G007082F00LogP5 * (q11EdgeS002G007082F00LogY ^ 2)) = N3.frac (857219119704347242308477926091337279840271520465798000641365239977608735821901628034958293213492856155372936087136182386920284961) (17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (857219119704347242308477926091337279840271520465798000641365239977608735821901628034958293213492856155372936087136182386920284961 : Int) * 17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561 = (857219119704347242308477926091337279840271520465798000641365239977608735821901628034958293213492856155372936087136182386920284961 : Int) * 17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561 := rfl
  have hBridge19 : (q11EdgeS002G007082F00LogP5 * (q11EdgeS002G007082F00LogY ^ 2)) = q11EdgeS002G007082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00LogY ^ 2) 5 q11EdgeS002G007082F00LogP5 q11EdgeS002G007082F00LogP6 q11EdgeS002G007082F00LogP5_exact hBridge19
def q11EdgeS002G007082F00LogPositive : QI := ⟨((2340530819971 : Rat) / 1099511627776), ((585132704993 : Rat) / 274877906944)⟩
theorem q11EdgeS002G007082F00LogPositive_exact : logPos q11EdgeS002G007082F00LogArgument q11EdgeS002G007082F00LogK = q11EdgeS002G007082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082F00LogArgument q11EdgeS002G007082F00LogK q11EdgeS002G007082F00LogDown q11EdgeS002G007082F00LogUp q11EdgeS002G007082F00LogY q11EdgeS002G007082F00LogH0 q11EdgeS002G007082F00LogP6 q11EdgeS002G007082F00LogPositive
    q11EdgeS002G007082F00LogDown_exact q11EdgeS002G007082F00LogUp_exact q11EdgeS002G007082F00LogY_exact q11EdgeS002G007082F00LogH0_exact q11EdgeS002G007082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F00LogDown = N3.frac (1155028414407) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082F00LogUp = N3.frac (144378551801) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G007082F00LogY = N3.frac (55516786631) (2254540042183) := rfl
  have hBridge7 : q11EdgeS002G007082F00LogH0 = N3.frac (11759004941334803352184495629951586724355569589913013488130824781667474240672544485390539836551782269966002884079622258927027372) (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785) := rfl
  have hBridge8 : q11EdgeS002G007082F00LogP6 = N3.frac (857219119704347242308477926091337279840271520465798000641365239977608735821901628034958293213492856155372936087136182386920284961) (17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1155028414407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1155028414406 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2254540042183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2254540042182 rfl
  have hInt15 : (0 : Int) * 2254540042183 ≤ (55516786631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55516786631 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G007082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55516786631 : Int) * (11759004941334803352184495629951586724355569589913013488130824781667474240672544485390539836551782269966002884079622258927027372 : Int) * (26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655 : Int) = (652822168320958950037570191634374173035940367899672939670784050417880327812106394135282296811750911064471421739379015763930013610420663732 : Int) * 2254540042183 * 11756627814831362566320594637072640713720537390000931651855534905361337713546795903710097767490453968499836630167911154813745785 := rfl
  have hBridge21 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogH0) = N3.frac (652822168320958950037570191634374173035940367899672939670784050417880327812106394135282296811750911064471421739379015763930013610420663732) (26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (652822168320958950037570191634374173035940367899672939670784050417880327812106394135282296811750911064471421739379015763930013610420663732 : Int) * (26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655 : Int) = (1305644336641917900075140383268748346071880735799345879341568100835760655624212788270564593623501822128942843478758031527860027220841327464 : Int) * 1 * 26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogH0)) = N3.frac (1305644336641917900075140383268748346071880735799345879341568100835760655624212788270564593623501822128942843478758031527860027220841327464) (26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38882429214741459687610766295252997310482061479326419327775921048835544220485798548068480113576485512279342664588300710914198922327852258134180207994240071818663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55516786631 : Int) * (857219119704347242308477926091337279840271520465798000641365239977608735821901628034958293213492856155372936087136182386920284961 : Int) * (38882429214741459687610766295252997310482061479326419327775921048835544220485798548068480113576485512279342664588300710914198922327852258134180207994240071818663 : Int) = (47590050964639893654373024905186159582348291762805657334753075180377015404226159100288307373317418225420614276981539461414553745385555156391 : Int) * 2254540042183 * 17246280166793059077141747427050602604170470174671319182456582706569639886299945542894726763618399515007228047867148051369366997885974161607304438561 := rfl
  have hBridge31 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) = N3.frac (47590050964639893654373024905186159582348291762805657334753075180377015404226159100288307373317418225420614276981539461414553745385555156391) (38882429214741459687610766295252997310482061479326419327775921048835544220485798548068480113576485512279342664588300710914198922327852258134180207994240071818663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2254540042183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (55516786631 : Int) * (55516786631 : Int) * (5082950801806523419405489 : Int) = (3082113597831980330161 : Int) * 2254540042183 * 2254540042183 := rfl
  have hBridge36 : (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) = N3.frac (3082113597831980330161) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G007082F00LogY ^ 2) = (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogY) := pow_two q11EdgeS002G007082F00LogY
  have hBridge38 : (q11EdgeS002G007082F00LogY ^ 2) = N3.frac (3082113597831980330161) (5082950801806523419405489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5082950801806523419405489 - (3082113597831980330161 : Int) * 1) * (5082950801806523419405489 : Int) = (5079868688208691439075328 : Int) * 1 * 5082950801806523419405489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2)) = N3.frac (5079868688208691439075328) (5082950801806523419405489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38882429214741459687610766295252997310482061479326419327775921048835544220485798548068480113576485512279342664588300710914198922327852258134180207994240071818663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5082950801806523419405489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38858852346014557602206564205924194422651719489252615791468571685842546620324967318385212429010267476153007498996239833948432275120804831241216814161911691083776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5079868688208691439075328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (47590050964639893654373024905186159582348291762805657334753075180377015404226159100288307373317418225420614276981539461414553745385555156391 : Int) * 5082950801806523419405489 * (38858852346014557602206564205924194422651719489252615791468571685842546620324967318385212429010267476153007498996239833948432275120804831241216814161911691083776 : Int) = (47590050964639893654373024905186159582348291762805657334753075180377015404226159100288307373317418225420614276981539461414553745385555156391 : Int) * 38882429214741459687610766295252997310482061479326419327775921048835544220485798548068480113576485512279342664588300710914198922327852258134180207994240071818663 * (5079868688208691439075328 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) / ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2))) = N3.frac (47590050964639893654373024905186159582348291762805657334753075180377015404226159100288307373317418225420614276981539461414553745385555156391) (38858852346014557602206564205924194422651719489252615791468571685842546620324967318385212429010267476153007498996239833948432275120804831241216814161911691083776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38858852346014557602206564205924194422651719489252615791468571685842546620324967318385212429010267476153007498996239833948432275120804831241216814161911691083776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19429426173007278801103282102962097211325859744626307895734285842921273310162483659192606214505133738076503749498119916974216137560402415620608407080955845541888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (47590050964639893654373024905186159582348291762805657334753075180377015404226159100288307373317418225420614276981539461414553745385555156391 : Int) * (19429426173007278801103282102962097211325859744626307895734285842921273310162483659192606214505133738076503749498119916974216137560402415620608407080955845541888 : Int) = (47590050964639893654373024905186159582348291762805657334753075180377015404226159100288307373317418225420614276981539461414553745385555156391 : Int) * 1 * 38858852346014557602206564205924194422651719489252615791468571685842546620324967318385212429010267476153007498996239833948432275120804831241216814161911691083776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) / ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2)))) = N3.frac (47590050964639893654373024905186159582348291762805657334753075180377015404226159100288307373317418225420614276981539461414553745385555156391) (19429426173007278801103282102962097211325859744626307895734285842921273310162483659192606214505133738076503749498119916974216137560402415620608407080955845541888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G007082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G007082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G007082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G007082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((144378551801 : Int) * 1099511627776 - (1155028414407 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G007082F00LogUp - q11EdgeS002G007082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1155028414407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1155028414407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1155028414407 : Int) = (1 : Int) * 1099511627776 * (1155028414407 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G007082F00LogUp - q11EdgeS002G007082F00LogDown) / q11EdgeS002G007082F00LogDown) = N3.frac (1) (1155028414407) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19429426173007278801103282102962097211325859744626307895734285842921273310162483659192606214505133738076503749498119916974216137560402415620608407080955845541888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1305644336641917900075140383268748346071880735799345879341568100835760655624212788270564593623501822128942843478758031527860027220841327464 : Int) * 19429426173007278801103282102962097211325859744626307895734285842921273310162483659192606214505133738076503749498119916974216137560402415620608407080955845541888 - (47590050964639893654373024905186159582348291762805657334753075180377015404226159100288307373317418225420614276981539461414553745385555156391 : Int) * 26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655) * (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 : Int) = (157916709134387776287213649472937642748232297031572303834443598314851650612307249108722824361224553139984480671905249523723592405533852728651247079192905213748061 : Int) * 26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655 * 19429426173007278801103282102962097211325859744626307895734285842921273310162483659192606214505133738076503749498119916974216137560402415620608407080955845541888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) / ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2))))) = N3.frac (157916709134387776287213649472937642748232297031572303834443598314851650612307249108722824361224553139984480671905249523723592405533852728651247079192905213748061) (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G007082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((157916709134387776287213649472937642748232297031572303834443598314851650612307249108722824361224553139984480671905249523723592405533852728651247079192905213748061 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520) * (305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000 : Int) = (650816482079944753101601060926179343140595482595570472836236060490095674263300694078611256040272842761886946212902538376255830478818259089999688111239265022651793968112385884877 : Int) * 3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) / ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2))))) + ((q11EdgeS002G007082F00LogK : Rat) * L2.lo)) = N3.frac (650816482079944753101601060926179343140595482595570472836236060490095674263300694078611256040272842761886946212902538376255830478818259089999688111239265022651793968112385884877) (305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19429426173007278801103282102962097211325859744626307895734285842921273310162483659192606214505133738076503749498119916974216137560402415620608407080955845541888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1305644336641917900075140383268748346071880735799345879341568100835760655624212788270564593623501822128942843478758031527860027220841327464 : Int) * 19429426173007278801103282102962097211325859744626307895734285842921273310162483659192606214505133738076503749498119916974216137560402415620608407080955845541888 + (47590050964639893654373024905186159582348291762805657334753075180377015404226159100288307373317418225420614276981539461414553745385555156391 : Int) * 26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655) * (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 : Int) = (157916709134387776302918366291268807654175395250283736496618534596577517532775763918247239444619185643079622105099997538112395116937760750918049815170138415357091 : Int) * 26505788169579731273303800568167394970346703594126129168783677535755379241557102007295055426920982216191441429407370985346778665622138448655 * 19429426173007278801103282102962097211325859744626307895734285842921273310162483659192606214505133738076503749498119916974216137560402415620608407080955845541888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) / ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2))))) = N3.frac (157916709134387776302918366291268807654175395250283736496618534596577517532775763918247239444619185643079622105099997538112395116937760750918049815170138415357091) (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1155028414407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((157916709134387776302918366291268807654175395250283736496618534596577517532775763918247239444619185643079622105099997538112395116937760750918049815170138415357091 : Int) * 1155028414407 + (1 : Int) * 3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520) * (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 : Int) = (157916709137163340331091742849185656691896633925816633574699811731303553259762228820307491781085305968714863225886035605663582037615032146582448544448490267532451 : Int) * 3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 * 1155028414407 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) / ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2))))) + ((q11EdgeS002G007082F00LogUp - q11EdgeS002G007082F00LogDown) / q11EdgeS002G007082F00LogDown)) = N3.frac (157916709137163340331091742849185656691896633925816633574699811731303553259762228820307491781085305968714863225886035605663582037615032146582448544448490267532451) (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G007082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((157916709137163340331091742849185656691896633925816633574699811731303553259762228820307491781085305968714863225886035605663582037615032146582448544448490267532451 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520) * (305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000 : Int) = (650816482080209451516736984248083202941907973205236397658076586497751955263041623796994157967113737674609602713734221275949115370717630120505196386590597138732706668908997016883 : Int) * 3205855318546201002182041546988746039868766857863340802796157164082010096176809803766780025393347066782623118667189786300745662697466398577400387168357714514411520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) / ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2))))) + ((q11EdgeS002G007082F00LogUp - q11EdgeS002G007082F00LogDown) / q11EdgeS002G007082F00LogDown)) + ((q11EdgeS002G007082F00LogK : Rat) * L2.hi)) = N3.frac (650816482080209451516736984248083202941907973205236397658076586497751955263041623796994157967113737674609602713734221275949115370717630120505196386590597138732706668908997016883) (305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2340530819971 : Int) * 305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000 ≤ (650816482079944753101601060926179343140595482595570472836236060490095674263300694078611256040272842761886946212902538376255830478818259089999688111239265022651793968112385884877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11294875686318797439228428381658326603144559608348191424150864263004186824905202063862087726080203898797411793801010666567406163483381480026690705382977733827642388156411543552 rfl
  have hInt114 : (650816482079944753101601060926179343140595482595570472836236060490095674263300694078611256040272842761886946212902538376255830478818259089999688111239265022651793968112385884877 : Int) * 1099511627776 < ((2340530819971 : Int)+1) * 305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294439312254870110392158285312794535170228744554949538334698962939030772603577788560258626975891524119259755132314958638542157921281709326686450465915785018172357611843588456447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) / ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2))))) + ((q11EdgeS002G007082F00LogK : Rat) * L2.lo))) = N3.frac (2340530819971) 1099511627776 := root129_rdn_cert (2340530819971 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2340530819972 : Int)-1) * 305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000 < (650816482080209451516736984248083202941907973205236397658076586497751955263041623796994157967113737674609602713734221275949115370717630120505196386590597138732706668908997016883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302333860982145245398462553900046818077640200030667738386371024998614455775702970091261318578325705163149374629028413295353044305173337445808283947493887110462000044555483742207 rfl
  have hInt118 : (650816482080209451516736984248083202941907973205236397658076586497751955263041623796994157967113737674609602713734221275949115370717630120505196386590597138732706668908997016883 : Int) * 1099511627776 ≤ (2340530819972 : Int) * 305734187941188907831386713694452861773373304163297729758849827202034959428482990624120714701971728018057166926115969305109564084765090806713141171298762752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3400326959043662432924159794406043695733104132629991372478802203420503652780020532859396123646022854907792297087556009756519779591753360904857223804875641537999955444516257792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) / ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2))))) + ((q11EdgeS002G007082F00LogUp - q11EdgeS002G007082F00LogDown) / q11EdgeS002G007082F00LogDown)) + ((q11EdgeS002G007082F00LogK : Rat) * L2.hi))) = N3.frac (2340530819972) 1099511627776 := root129_rup_cert (2340530819972 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G007082F00LogPositive.lo = N3.frac (2340530819971) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G007082F00LogPositive.hi = N3.frac (585132704993) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2340530819971 : Int) * 1099511627776 = (2340530819971 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) / ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2))))) + ((q11EdgeS002G007082F00LogK : Rat) * L2.lo))) = q11EdgeS002G007082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2340530819972 : Int) * 274877906944 = (585132704993 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G007082F00LogY * q11EdgeS002G007082F00LogP6) / ((1 : Rat) - (q11EdgeS002G007082F00LogY ^ 2))))) + ((q11EdgeS002G007082F00LogUp - q11EdgeS002G007082F00LogDown) / q11EdgeS002G007082F00LogDown)) + ((q11EdgeS002G007082F00LogK : Rat) * L2.hi))) = q11EdgeS002G007082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G007082F00LogValue : QI := ⟨((2340530819971 : Rat) / 1099511627776), ((585132704993 : Rat) / 274877906944)⟩
theorem q11EdgeS002G007082F00LogValue_exact : logI q11EdgeS002G007082F00LogArgument = q11EdgeS002G007082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082F00LogArgument q11EdgeS002G007082F00LogK q11EdgeS002G007082F00LogPositive q11EdgeS002G007082F00LogValue q11EdgeS002G007082F00LogK_exact q11EdgeS002G007082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F00LogArgument = N3.frac (13250061614027658756749023539117899751973801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (13250061614027658756749023539117899751973801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13250061614027658756749023539117899751973800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082F00LogPositive.lo = N3.frac (2340530819971) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G007082F00LogPositive.hi = N3.frac (585132704993) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G007082F00LogValue.lo = N3.frac (2340530819971) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G007082F00LogValue.hi = N3.frac (585132704993) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2340530819971 : Int) * 1099511627776 = (2340530819971 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G007082F00LogPositive.lo = q11EdgeS002G007082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (585132704993 : Int) * 274877906944 = (585132704993 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G007082F00LogPositive.hi = q11EdgeS002G007082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082F00AtanMagnitude : Rat := ((3634975291448502974349 : Rat) / 192396061775000000000)
def q11EdgeS002G007082F00AtanReduced : Rat := ((192396061775000000000 : Rat) / 3634975291448502974349)
def q11EdgeS002G007082F00AtanRatio : Rat := ((192396061775000000000 : Rat) / 3634975291448502974349)
def q11EdgeS002G007082F00AtanDown : Rat := ((29098094223 : Rat) / 549755813888)
def q11EdgeS002G007082F00AtanUp : Rat := ((58196188447 : Rat) / 1099511627776)
def q11EdgeS002G007082F00AtanIndex : Nat := 0
theorem q11EdgeS002G007082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082F00AtanArgument = q11EdgeS002G007082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082F00AtanArgument = N3.frac (3634975291448502974349) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (3634975291448502974349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634975291448502974349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082F00AtanMagnitude = N3.frac (3634975291448502974349) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3634975291448502974349 : Int) * 192396061775000000000 = (3634975291448502974349 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082F00AtanArgument = q11EdgeS002G007082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082F00AtanMagnitude = q11EdgeS002G007082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G007082F00AtanMagnitude = N3.frac (3634975291448502974349) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (3634975291448502974349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3442579229673502974348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3634975291448502974349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3634975291448502974349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (3634975291448502974349 : Int) = (192396061775000000000 : Int) * 1 * (3634975291448502974349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082F00AtanMagnitude) = N3.frac (192396061775000000000) (3634975291448502974349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082F00AtanReduced = N3.frac (192396061775000000000) (3634975291448502974349) := rfl
  have hInt14 : (3634975291448502974349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3634975291448502974349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 3634975291448502974349 = (192396061775000000000 : Int) * 3634975291448502974349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082F00AtanMagnitude) = q11EdgeS002G007082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082F00AtanIndex_exact : atIdx q11EdgeS002G007082F00AtanReduced = q11EdgeS002G007082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G007082F00AtanReduced = N3.frac (192396061775000000000) (3634975291448502974349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3634975291448502974349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3634975291448502974348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (192396061775000000000 : Int) * 8 < (1 : Int) * 3634975291448502974349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095806797248502974348 rfl
  have hBridge13 : q11EdgeS002G007082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082F00AtanIndex]
theorem q11EdgeS002G007082F00AtanRatio_exact : (q11EdgeS002G007082F00AtanReduced - (q11EdgeS002G007082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082F00AtanReduced * ((q11EdgeS002G007082F00AtanIndex : Rat) / 4)) = q11EdgeS002G007082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G007082F00AtanReduced = N3.frac (192396061775000000000) (3634975291448502974349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3634975291448502974349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3634975291448502974349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 1 - (0 : Int) * 3634975291448502974349) * (3634975291448502974349 : Int) = (192396061775000000000 : Int) * 3634975291448502974349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082F00AtanReduced - ((q11EdgeS002G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (192396061775000000000) (3634975291448502974349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3634975291448502974349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3634975291448502974349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082F00AtanReduced * ((q11EdgeS002G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082F00AtanReduced * ((q11EdgeS002G007082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3634975291448502974349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3634975291448502974349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (192396061775000000000 : Int) * 1 * (3634975291448502974349 : Int) = (192396061775000000000 : Int) * 3634975291448502974349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082F00AtanReduced - ((q11EdgeS002G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082F00AtanReduced * ((q11EdgeS002G007082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (192396061775000000000) (3634975291448502974349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082F00AtanRatio = N3.frac (192396061775000000000) (3634975291448502974349) := rfl
  have hInt35 : (3634975291448502974349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3634975291448502974349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (192396061775000000000 : Int) * 3634975291448502974349 = (192396061775000000000 : Int) * 3634975291448502974349 := rfl
  have hBridge38 : ((q11EdgeS002G007082F00AtanReduced - ((q11EdgeS002G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082F00AtanReduced * ((q11EdgeS002G007082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082F00AtanDown_exact : rdn q11EdgeS002G007082F00AtanRatio = q11EdgeS002G007082F00AtanDown := by
  have hBridge1 : q11EdgeS002G007082F00AtanRatio = N3.frac (192396061775000000000) (3634975291448502974349) := rfl
  have hInt2 : 0 < (3634975291448502974349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58196188446 : Int) * 3634975291448502974349 ≤ (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2231250462594091828346 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 < ((58196188446 : Int)+1) * 3634975291448502974349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1403724828854411146002 rfl
  have hBridge5 : (rdn q11EdgeS002G007082F00AtanRatio) = N3.frac (58196188446) 1099511627776 := root129_rdn_cert (58196188446 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58196188446 : Int) * 549755813888 = (29098094223 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082F00AtanRatio) = q11EdgeS002G007082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082F00AtanUp_exact : rup q11EdgeS002G007082F00AtanRatio = q11EdgeS002G007082F00AtanUp := by
  have hBridge1 : q11EdgeS002G007082F00AtanRatio = N3.frac (192396061775000000000) (3634975291448502974349) := rfl
  have hInt2 : 0 < (3634975291448502974349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58196188447 : Int)-1) * 3634975291448502974349 < (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231250462594091828345 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 ≤ (58196188447 : Int) * 3634975291448502974349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1403724828854411146003 rfl
  have hBridge5 : (rup q11EdgeS002G007082F00AtanRatio) = N3.frac (58196188447) 1099511627776 := root129_rup_cert (58196188447 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082F00AtanUp = N3.frac (58196188447) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58196188447 : Int) * 1099511627776 = (58196188447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082F00AtanRatio) = q11EdgeS002G007082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082F00AtanH0 : Rat := ((88178211779255662566785070210245868566519240197199060380330587096721039413250537723682553671661692092633347424139373143 : Rat) / (35 * 2 ^ 390))
def q11EdgeS002G007082F00AtanH1 : Rat := ((291539586701137592077859468711325945052383095306900460283887905963448448917192313418483816255579 : Rat) / (105 * 2 ^ 312))
def q11EdgeS002G007082F00AtanH2 : Rat := ((192863034600458426702593910733760847659664360197300902062745506697559063 : Rat) / (35 * 2 ^ 234))
def q11EdgeS002G007082F00AtanH3 : Rat := ((91145275910813515800107325796433755819679076405 : Rat) / (7 * 2 ^ 156))
def q11EdgeS002G007082F00AtanH4 : Rat := ((301538701104866814243493 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G007082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082F00AtanP1 : Rat := ((846699087410585973729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G007082F00AtanP2 : Rat := ((716899344621919107351281412668991078165441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G007082F00AtanP3 : Rat := ((606998020856626083859457556435401339970420908244938143941699489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G007082F00AtanP4 : Rat := ((513944670319337136549181820692200680226308219475366535516640030830343189898166724481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G007082F00AtanP5 : Rat := ((435156483338917224867281501764960476715566419896983380988461797925984339924302427615425989770017847159649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G007082F00AtanP6 : Rat := ((368446597323861074299897637609044152421470575840095333022281163191187608005562827452489815047903670714636722086215781582861121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G007082F00AtanH6_exact : hsum (-q11EdgeS002G007082F00AtanDown ^ 2) 6 0 = q11EdgeS002G007082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge8 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (-846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082F00AtanH5_exact : hsum (-q11EdgeS002G007082F00AtanDown ^ 2) 5 1 = q11EdgeS002G007082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge8 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (-846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-846699087410585973729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH6)) = q11EdgeS002G007082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F00AtanDown ^ 2) 5 0 q11EdgeS002G007082F00AtanH6 q11EdgeS002G007082F00AtanH5 q11EdgeS002G007082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_50c62a096a5e0355 : q11EdgeS002G007082F00AtanH4 = N3.frac (301538701104866814243493) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanH4_exact : hsum (-q11EdgeS002G007082F00AtanDown ^ 2) 4 2 = q11EdgeS002G007082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge8 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (-846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F00AtanH4 = N3.frac (301538701104866814243493) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_50c62a096a5e0355
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-846699087410585973729 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-76972644310053270339 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH5) = N3.frac (-76972644310053270339) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-76972644310053270339 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301538701104866814243493 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH5)) = N3.frac (301538701104866814243493) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301538701104866814243493 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301538701104866814243493 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH5)) = q11EdgeS002G007082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F00AtanDown ^ 2) 4 1 q11EdgeS002G007082F00AtanH5 q11EdgeS002G007082F00AtanH4 q11EdgeS002G007082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2170944c942688e9 : q11EdgeS002G007082F00AtanH3 = N3.frac (91145275910813515800107325796433755819679076405) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanH3_exact : hsum (-q11EdgeS002G007082F00AtanDown ^ 2) 3 3 = q11EdgeS002G007082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge8 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (-846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F00AtanH3 = N3.frac (91145275910813515800107325796433755819679076405) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2170944c942688e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F00AtanH4 = N3.frac (301538701104866814243493) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_50c62a096a5e0355
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-846699087410585973729 : Int) * (301538701104866814243493 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-28368060338273798231853749761990415545243933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH4) = N3.frac (-28368060338273798231853749761990415545243933) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-28368060338273798231853749761990415545243933 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91145275910813515800107325796433755819679076405 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH4)) = N3.frac (91145275910813515800107325796433755819679076405) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91145275910813515800107325796433755819679076405 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91145275910813515800107325796433755819679076405 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH4)) = q11EdgeS002G007082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F00AtanDown ^ 2) 3 2 q11EdgeS002G007082F00AtanH4 q11EdgeS002G007082F00AtanH3 q11EdgeS002G007082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d24f5ce6180b43d9 : q11EdgeS002G007082F00AtanH2 = N3.frac (192863034600458426702593910733760847659664360197300902062745506697559063) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanH2_exact : hsum (-q11EdgeS002G007082F00AtanDown ^ 2) 2 4 = q11EdgeS002G007082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge8 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (-846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F00AtanH2 = N3.frac (192863034600458426702593910733760847659664360197300902062745506697559063) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d24f5ce6180b43d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F00AtanH3 = N3.frac (91145275910813515800107325796433755819679076405) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2170944c942688e9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-846699087410585973729 : Int) * (91145275910813515800107325796433755819679076405 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-77172621935471869115850681999173001793338204693984296361034313764245 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH3) = N3.frac (-77172621935471869115850681999173001793338204693984296361034313764245) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-77172621935471869115850681999173001793338204693984296361034313764245 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (192863034600458426702593910733760847659664360197300902062745506697559063 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH3)) = N3.frac (192863034600458426702593910733760847659664360197300902062745506697559063) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (192863034600458426702593910733760847659664360197300902062745506697559063 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (192863034600458426702593910733760847659664360197300902062745506697559063 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH3)) = q11EdgeS002G007082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F00AtanDown ^ 2) 2 3 q11EdgeS002G007082F00AtanH3 q11EdgeS002G007082F00AtanH2 q11EdgeS002G007082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d7b8944b67ef6898 : q11EdgeS002G007082F00AtanH1 = N3.frac (291539586701137592077859468711325945052383095306900460283887905963448448917192313418483816255579) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanH1_exact : hsum (-q11EdgeS002G007082F00AtanDown ^ 2) 1 5 = q11EdgeS002G007082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge8 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (-846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F00AtanH1 = N3.frac (291539586701137592077859468711325945052383095306900460283887905963448448917192313418483816255579) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d7b8944b67ef6898
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F00AtanH2 = N3.frac (192863034600458426702593910733760847659664360197300902062745506697559063) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d24f5ce6180b43d9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-846699087410585973729 : Int) * (192863034600458426702593910733760847659664360197300902062745506697559063 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-163296955391444416528301726347502705318471203016053535769729618665218072293212259989343855927 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH2) = N3.frac (-163296955391444416528301726347502705318471203016053535769729618665218072293212259989343855927) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-163296955391444416528301726347502705318471203016053535769729618665218072293212259989343855927 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291539586701137592077859468711325945052383095306900460283887905963448448917192313418483816255579 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH2)) = N3.frac (291539586701137592077859468711325945052383095306900460283887905963448448917192313418483816255579) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291539586701137592077859468711325945052383095306900460283887905963448448917192313418483816255579 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291539586701137592077859468711325945052383095306900460283887905963448448917192313418483816255579 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH2)) = q11EdgeS002G007082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F00AtanDown ^ 2) 1 4 q11EdgeS002G007082F00AtanH2 q11EdgeS002G007082F00AtanH1 q11EdgeS002G007082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ed59fbcb3d748b7 : q11EdgeS002G007082F00AtanH0 = N3.frac (88178211779255662566785070210245868566519240197199060380330587096721039413250537723682553671661692092633347424139373143) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanH0_exact : hsum (-q11EdgeS002G007082F00AtanDown ^ 2) 0 6 = q11EdgeS002G007082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge8 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (-846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F00AtanH0 = N3.frac (88178211779255662566785070210245868566519240197199060380330587096721039413250537723682553671661692092633347424139373143) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ed59fbcb3d748b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F00AtanH1 = N3.frac (291539586701137592077859468711325945052383095306900460283887905963448448917192313418483816255579) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d7b8944b67ef6898
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-846699087410585973729 : Int) * (291539586701137592077859468711325945052383095306900460283887905963448448917192313418483816255579 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-82282100667970868719979614075826356859375768643540155873590128789377354903214045885402739280518942773499274147894697 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH1) = N3.frac (-82282100667970868719979614075826356859375768643540155873590128789377354903214045885402739280518942773499274147894697) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-82282100667970868719979614075826356859375768643540155873590128789377354903214045885402739280518942773499274147894697 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88178211779255662566785070210245868566519240197199060380330587096721039413250537723682553671661692092633347424139373143 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH1)) = N3.frac (88178211779255662566785070210245868566519240197199060380330587096721039413250537723682553671661692092633347424139373143) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88178211779255662566785070210245868566519240197199060380330587096721039413250537723682553671661692092633347424139373143 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88178211779255662566785070210245868566519240197199060380330587096721039413250537723682553671661692092633347424139373143 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082F00AtanDown ^ 2)) * q11EdgeS002G007082F00AtanH1)) = q11EdgeS002G007082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F00AtanDown ^ 2) 0 5 q11EdgeS002G007082F00AtanH1 q11EdgeS002G007082F00AtanH0 q11EdgeS002G007082F00AtanH1_exact hBridge33
theorem q11EdgeS002G007082F00AtanP0_exact : (q11EdgeS002G007082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G007082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_64126a1942d9f937 : q11EdgeS002G007082F00AtanP1 = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanP1_exact : (q11EdgeS002G007082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G007082F00AtanP1 = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_64126a1942d9f937
  have hBridge2 : q11EdgeS002G007082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge10 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (846699087410585973729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F00AtanP0 * (q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (846699087410585973729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (846699087410585973729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F00AtanP0 * (q11EdgeS002G007082F00AtanDown ^ 2)) = q11EdgeS002G007082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00AtanDown ^ 2) 0 q11EdgeS002G007082F00AtanP0 q11EdgeS002G007082F00AtanP1 q11EdgeS002G007082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7ea7da029139fec2 : q11EdgeS002G007082F00AtanP2 = N3.frac (716899344621919107351281412668991078165441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanP2_exact : (q11EdgeS002G007082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G007082F00AtanP2 = N3.frac (716899344621919107351281412668991078165441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ea7da029139fec2
  have hBridge2 : q11EdgeS002G007082F00AtanP1 = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_64126a1942d9f937
  have hBridge3 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge10 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (846699087410585973729 : Int) * (846699087410585973729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (716899344621919107351281412668991078165441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F00AtanP1 * (q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (716899344621919107351281412668991078165441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (716899344621919107351281412668991078165441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (716899344621919107351281412668991078165441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F00AtanP1 * (q11EdgeS002G007082F00AtanDown ^ 2)) = q11EdgeS002G007082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00AtanDown ^ 2) 1 q11EdgeS002G007082F00AtanP1 q11EdgeS002G007082F00AtanP2 q11EdgeS002G007082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8f8454fc65b71b3b : q11EdgeS002G007082F00AtanP3 = N3.frac (606998020856626083859457556435401339970420908244938143941699489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanP3_exact : (q11EdgeS002G007082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G007082F00AtanP3 = N3.frac (606998020856626083859457556435401339970420908244938143941699489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f8454fc65b71b3b
  have hBridge2 : q11EdgeS002G007082F00AtanP2 = N3.frac (716899344621919107351281412668991078165441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ea7da029139fec2
  have hBridge3 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge10 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (716899344621919107351281412668991078165441 : Int) * (846699087410585973729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (606998020856626083859457556435401339970420908244938143941699489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F00AtanP2 * (q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (606998020856626083859457556435401339970420908244938143941699489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (606998020856626083859457556435401339970420908244938143941699489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (606998020856626083859457556435401339970420908244938143941699489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F00AtanP2 * (q11EdgeS002G007082F00AtanDown ^ 2)) = q11EdgeS002G007082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00AtanDown ^ 2) 2 q11EdgeS002G007082F00AtanP2 q11EdgeS002G007082F00AtanP3 q11EdgeS002G007082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_68f8a6e5f16d35a2 : q11EdgeS002G007082F00AtanP4 = N3.frac (513944670319337136549181820692200680226308219475366535516640030830343189898166724481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanP4_exact : (q11EdgeS002G007082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G007082F00AtanP4 = N3.frac (513944670319337136549181820692200680226308219475366535516640030830343189898166724481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_68f8a6e5f16d35a2
  have hBridge2 : q11EdgeS002G007082F00AtanP3 = N3.frac (606998020856626083859457556435401339970420908244938143941699489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f8454fc65b71b3b
  have hBridge3 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge10 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (606998020856626083859457556435401339970420908244938143941699489 : Int) * (846699087410585973729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (513944670319337136549181820692200680226308219475366535516640030830343189898166724481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F00AtanP3 * (q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (513944670319337136549181820692200680226308219475366535516640030830343189898166724481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (513944670319337136549181820692200680226308219475366535516640030830343189898166724481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (513944670319337136549181820692200680226308219475366535516640030830343189898166724481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F00AtanP3 * (q11EdgeS002G007082F00AtanDown ^ 2)) = q11EdgeS002G007082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00AtanDown ^ 2) 3 q11EdgeS002G007082F00AtanP3 q11EdgeS002G007082F00AtanP4 q11EdgeS002G007082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b3975b5af728ed1c : q11EdgeS002G007082F00AtanP5 = N3.frac (435156483338917224867281501764960476715566419896983380988461797925984339924302427615425989770017847159649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanP5_exact : (q11EdgeS002G007082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G007082F00AtanP5 = N3.frac (435156483338917224867281501764960476715566419896983380988461797925984339924302427615425989770017847159649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b3975b5af728ed1c
  have hBridge2 : q11EdgeS002G007082F00AtanP4 = N3.frac (513944670319337136549181820692200680226308219475366535516640030830343189898166724481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_68f8a6e5f16d35a2
  have hBridge3 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge10 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (513944670319337136549181820692200680226308219475366535516640030830343189898166724481 : Int) * (846699087410585973729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (435156483338917224867281501764960476715566419896983380988461797925984339924302427615425989770017847159649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F00AtanP4 * (q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (435156483338917224867281501764960476715566419896983380988461797925984339924302427615425989770017847159649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (435156483338917224867281501764960476715566419896983380988461797925984339924302427615425989770017847159649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (435156483338917224867281501764960476715566419896983380988461797925984339924302427615425989770017847159649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F00AtanP4 * (q11EdgeS002G007082F00AtanDown ^ 2)) = q11EdgeS002G007082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00AtanDown ^ 2) 4 q11EdgeS002G007082F00AtanP4 q11EdgeS002G007082F00AtanP5 q11EdgeS002G007082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9363bda680143754 : q11EdgeS002G007082F00AtanP6 = N3.frac (368446597323861074299897637609044152421470575840095333022281163191187608005562827452489815047903670714636722086215781582861121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanP6_exact : (q11EdgeS002G007082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G007082F00AtanP6 = N3.frac (368446597323861074299897637609044152421470575840095333022281163191187608005562827452489815047903670714636722086215781582861121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9363bda680143754
  have hBridge2 : q11EdgeS002G007082F00AtanP5 = N3.frac (435156483338917224867281501764960476715566419896983380988461797925984339924302427615425989770017847159649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b3975b5af728ed1c
  have hBridge3 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29098094223 : Int) * (29098094223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (846699087410585973729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F00AtanDown ^ 2) = (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanDown) := pow_two q11EdgeS002G007082F00AtanDown
  have hBridge10 : (q11EdgeS002G007082F00AtanDown ^ 2) = N3.frac (846699087410585973729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (435156483338917224867281501764960476715566419896983380988461797925984339924302427615425989770017847159649 : Int) * (846699087410585973729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (368446597323861074299897637609044152421470575840095333022281163191187608005562827452489815047903670714636722086215781582861121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F00AtanP5 * (q11EdgeS002G007082F00AtanDown ^ 2)) = N3.frac (368446597323861074299897637609044152421470575840095333022281163191187608005562827452489815047903670714636722086215781582861121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368446597323861074299897637609044152421470575840095333022281163191187608005562827452489815047903670714636722086215781582861121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (368446597323861074299897637609044152421470575840095333022281163191187608005562827452489815047903670714636722086215781582861121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F00AtanP5 * (q11EdgeS002G007082F00AtanDown ^ 2)) = q11EdgeS002G007082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F00AtanDown ^ 2) 5 q11EdgeS002G007082F00AtanP5 q11EdgeS002G007082F00AtanP6 q11EdgeS002G007082F00AtanP5_exact hBridge19
def q11EdgeS002G007082F00AtanSeries : QI := ⟨((10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603 : Rat) / (455 * 2 ^ 507)), ((10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS002G007082F00AtanShifted : QI := ⟨((10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603 : Rat) / (455 * 2 ^ 507)), ((10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS002G007082F00AtanPositive : QI := ⟨((5519467438216665833935189260408421557678620016623485641788045805194662225482213769947896785715964989150093616578752206783622670458301102312988578533077164439319012816679 : Rat) / (8678436279296875 * 2 ^ 507)), ((5519467438219972964463119863270445996690118464292061627437215167894170308013283110499255038149098737393182298497583654557157280888462600636620712775182321842447241332953 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS002G007082F00AtanValue : QI := ⟨((417241722989 : Rat) / 274877906944), ((834483445979 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b3d5182204921d92 : q11EdgeS002G007082F00AtanSeries.lo = N3.frac (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afee1f2f97244375 : q11EdgeS002G007082F00AtanSeries.hi = N3.frac (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanSeries_exact : atser q11EdgeS002G007082F00AtanRatio = q11EdgeS002G007082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082F00AtanRatio q11EdgeS002G007082F00AtanDown q11EdgeS002G007082F00AtanUp q11EdgeS002G007082F00AtanH0 q11EdgeS002G007082F00AtanP6 q11EdgeS002G007082F00AtanSeries
    q11EdgeS002G007082F00AtanDown_exact q11EdgeS002G007082F00AtanUp_exact q11EdgeS002G007082F00AtanH0_exact q11EdgeS002G007082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F00AtanDown = N3.frac (29098094223) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G007082F00AtanUp = N3.frac (58196188447) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082F00AtanH0 = N3.frac (88178211779255662566785070210245868566519240197199060380330587096721039413250537723682553671661692092633347424139373143) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ed59fbcb3d748b7
  have hBridge7 : q11EdgeS002G007082F00AtanP6 = N3.frac (368446597323861074299897637609044152421470575840095333022281163191187608005562827452489815047903670714636722086215781582861121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9363bda680143754
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (29098094223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29098094223 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (29098094223 : Int) * (88178211779255662566785070210245868566519240197199060380330587096721039413250537723682553671661692092633347424139373143 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (2565817914768429746174606003167404703545050794400467359633925639229296819193260781389130885279266521491059187539501824399169652889 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanH0) = N3.frac (2565817914768429746174606003167404703545050794400467359633925639229296819193260781389130885279266521491059187539501824399169652889) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29098094223 : Int) * (368446597323861074299897637609044152421470575840095333022281163191187608005562827452489815047903670714636722086215781582861121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (10721093805073449186140425218403075184127124424017161381584900644935216381015856261358839694211744269082065084480571942007680980781403983 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanP6) = N3.frac (10721093805073449186140425218403075184127124424017161381584900644935216381015856261358839694211744269082065084480571942007680980781403983) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10721093805073449186140425218403075184127124424017161381584900644935216381015856261358839694211744269082065084480571942007680980781403983 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (10721093805073449186140425218403075184127124424017161381584900644935216381015856261358839694211744269082065084480571942007680980781403983 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanP6) / (13 : Rat)) = N3.frac (10721093805073449186140425218403075184127124424017161381584900644935216381015856261358839694211744269082065084480571942007680980781403983) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((2565817914768429746174606003167404703545050794400467359633925639229296819193260781389130885279266521491059187539501824399169652889 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (10721093805073449186140425218403075184127124424017161381584900644935216381015856261358839694211744269082065084480571942007680980781403983 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanH0) - ((q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanP6) / (13 : Rat))) = N3.frac (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((2565817914768429746174606003167404703545050794400467359633925639229296819193260781389130885279266521491059187539501824399169652889 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (10721093805073449186140425218403075184127124424017161381584900644935216381015856261358839694211744269082065084480571942007680980781403983 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (10081121458178299064563535211390978096056925225971637231629397716589362522332530889919636804227226894006023251987308024776701374767065377575391967923902413 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanH0) + ((q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanP6) / (13 : Rat))) = N3.frac (10081121458178299064563535211390978096056925225971637231629397716589362522332530889919636804227226894006023251987308024776701374767065377575391967923902413) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58196188447 : Int) * 549755813888 - (29098094223 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G007082F00AtanUp - q11EdgeS002G007082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((10081121458178299064563535211390978096056925225971637231629397716589362522332530889919636804227226894006023251987308024776701374767065377575391967923902413 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanH0) + ((q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G007082F00AtanUp - q11EdgeS002G007082F00AtanDown)) = N3.frac (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082F00AtanSeries.lo = N3.frac (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3d5182204921d92
  have hBridge52 : q11EdgeS002G007082F00AtanSeries.hi = N3.frac (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_afee1f2f97244375
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanH0) - ((q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanP6) / (13 : Rat))) = q11EdgeS002G007082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanH0) + ((q11EdgeS002G007082F00AtanDown * q11EdgeS002G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G007082F00AtanUp - q11EdgeS002G007082F00AtanDown)) = q11EdgeS002G007082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e8bd5f5f63ae1457 : q11EdgeS002G007082F00AtanShifted.lo = N3.frac (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28f4379c15503489 : q11EdgeS002G007082F00AtanShifted.hi = N3.frac (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanShifted_exact : atanS q11EdgeS002G007082F00AtanReduced = q11EdgeS002G007082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082F00AtanReduced q11EdgeS002G007082F00AtanRatio q11EdgeS002G007082F00AtanIndex q11EdgeS002G007082F00AtanSeries q11EdgeS002G007082F00AtanShifted
    q11EdgeS002G007082F00AtanIndex_exact q11EdgeS002G007082F00AtanRatio_exact q11EdgeS002G007082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F00AtanSeries.lo = N3.frac (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3d5182204921d92
  have hBridge5 : q11EdgeS002G007082F00AtanSeries.hi = N3.frac (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_afee1f2f97244375
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082F00AtanSeries.lo) = N3.frac (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082F00AtanSeries.hi) = N3.frac (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082F00AtanShifted.lo = N3.frac (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8bd5f5f63ae1457
  have hBridge17 : q11EdgeS002G007082F00AtanShifted.hi = N3.frac (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28f4379c15503489
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082F00AtanSeries.lo) = q11EdgeS002G007082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082F00AtanSeries.hi) = q11EdgeS002G007082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b9361fc3685c9215 : q11EdgeS002G007082F00AtanPositive.lo = N3.frac (5519467438216665833935189260408421557678620016623485641788045805194662225482213769947896785715964989150093616578752206783622670458301102312988578533077164439319012816679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63917792530938cb : q11EdgeS002G007082F00AtanPositive.hi = N3.frac (5519467438219972964463119863270445996690118464292061627437215167894170308013283110499255038149098737393182298497583654557157280888462600636620712775182321842447241332953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F00AtanPositive_exact : atanP q11EdgeS002G007082F00AtanMagnitude = q11EdgeS002G007082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082F00AtanMagnitude q11EdgeS002G007082F00AtanReduced q11EdgeS002G007082F00AtanShifted q11EdgeS002G007082F00AtanPositive
    q11EdgeS002G007082F00AtanReduced_exact q11EdgeS002G007082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F00AtanMagnitude = N3.frac (3634975291448502974349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (3634975291448502974349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3442579229673502974348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082F00AtanShifted.lo = N3.frac (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8bd5f5f63ae1457
  have hBridge24 : q11EdgeS002G007082F00AtanShifted.hi = N3.frac (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28f4379c15503489
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (10081121458351687198156525502562685461725368911166414106008372554680294702096879539963947516770530028392484292865936107498898642029935107669883687871944653 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5519467438216665833935189260408421557678620016623485641788045805194662225482213769947896785715964989150093616578752206783622670458301102312988578533077164439319012816679 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082F00AtanShifted.hi) = N3.frac (5519467438216665833935189260408421557678620016623485641788045805194662225482213769947896785715964989150093616578752206783622670458301102312988578533077164439319012816679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (10081121458178298314086968856249535066227159937756374342730688035388065811389485744454490133117288598887244657165209189032145461127029437037723313225623603 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5519467438219972964463119863270445996690118464292061627437215167894170308013283110499255038149098737393182298497583654557157280888462600636620712775182321842447241332953 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082F00AtanShifted.lo) = N3.frac (5519467438219972964463119863270445996690118464292061627437215167894170308013283110499255038149098737393182298497583654557157280888462600636620712775182321842447241332953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082F00AtanPositive.lo = N3.frac (5519467438216665833935189260408421557678620016623485641788045805194662225482213769947896785715964989150093616578752206783622670458301102312988578533077164439319012816679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9361fc3685c9215
  have hBridge46 : q11EdgeS002G007082F00AtanPositive.hi = N3.frac (5519467438219972964463119863270445996690118464292061627437215167894170308013283110499255038149098737393182298497583654557157280888462600636620712775182321842447241332953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63917792530938cb
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5519467438216665833935189260408421557678620016623485641788045805194662225482213769947896785715964989150093616578752206783622670458301102312988578533077164439319012816679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5519467438216665833935189260408421557678620016623485641788045805194662225482213769947896785715964989150093616578752206783622670458301102312988578533077164439319012816679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082F00AtanShifted.hi) = q11EdgeS002G007082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5519467438219972964463119863270445996690118464292061627437215167894170308013283110499255038149098737393182298497583654557157280888462600636620712775182321842447241332953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5519467438219972964463119863270445996690118464292061627437215167894170308013283110499255038149098737393182298497583654557157280888462600636620712775182321842447241332953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082F00AtanShifted.lo) = q11EdgeS002G007082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082F00AtanValue_exact : atanI q11EdgeS002G007082F00AtanArgument = q11EdgeS002G007082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082F00AtanArgument q11EdgeS002G007082F00AtanMagnitude q11EdgeS002G007082F00AtanPositive q11EdgeS002G007082F00AtanValue
    q11EdgeS002G007082F00AtanMagnitude_exact q11EdgeS002G007082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F00AtanArgument = N3.frac (3634975291448502974349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (3634975291448502974349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634975291448502974349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082F00AtanPositive.lo = N3.frac (5519467438216665833935189260408421557678620016623485641788045805194662225482213769947896785715964989150093616578752206783622670458301102312988578533077164439319012816679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9361fc3685c9215
  have hBridge10 : q11EdgeS002G007082F00AtanPositive.hi = N3.frac (5519467438219972964463119863270445996690118464292061627437215167894170308013283110499255038149098737393182298497583654557157280888462600636620712775182321842447241332953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63917792530938cb
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1668966891956 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5519467438216665833935189260408421557678620016623485641788045805194662225482213769947896785715964989150093616578752206783622670458301102312988578533077164439319012816679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 612542642511530572879578971854457753934670101756150405936739582357121701603751808630791588918928264590719119551849306421624479393093756193857317501270159012133972475904 rfl
  have hInt13 : (5519467438216665833935189260408421557678620016623485641788045805194662225482213769947896785715964989150093616578752206783622670458301102312988578533077164439319012816679 : Int) * 1099511627776 < ((1668966891956 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3023670068896537178233705481408622359001297014820007990584006444214511299773511185685340959929427183416247289818365127926993322678141238530909479503529840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS002G007082F00AtanPositive.lo) = N3.frac (1668966891956) 1099511627776 := root129_rdn_cert (1668966891956 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1668966891958 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5519467438219972964463119863270445996690118464292061627437215167894170308013283110499255038149098737393182298497583654557157280888462600636620712775182321842447241332953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 612558401136142207355789790817272217971837130241814053460662933990089423777286274800259167549189615080416959439405399213903265701721930627080213774685729395861018902527 rfl
  have hInt17 : (5519467438219972964463119863270445996690118464292061627437215167894170308013283110499255038149098737393182298497583654557157280888462600636620712775182321842447241332953 : Int) * 1099511627776 ≤ (1668966891958 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3023654310271925543757494662445807894964129986334344343060083092581543577599976719515873381299165832926549449930809035134714536369513064097686583230114270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS002G007082F00AtanPositive.hi) = N3.frac (1668966891958) 1099511627776 := root129_rup_cert (1668966891958 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082F00AtanValue.lo = N3.frac (417241722989) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G007082F00AtanValue.hi = N3.frac (834483445979) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668966891956 : Int) * 274877906944 = (417241722989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082F00AtanPositive.lo) = q11EdgeS002G007082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668966891958 : Int) * 549755813888 = (834483445979 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082F00AtanPositive.hi) = q11EdgeS002G007082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082F00 : EV := ⟨⟨((460552166121 : Rat) / 1099511627776), ((115138041531 : Rat) / 274877906944)⟩, ⟨((2340530819971 : Rat) / 2199023255552), ((585132704993 : Rat) / 549755813888)⟩, ⟨((417241722989 : Rat) / 274877906944), ((834483445979 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G007082F00AtU_exact : edge q11EdgeS002G007082F00U q11EdgeS002G007082Y = q11EdgeS002G007082F00 := by
  refine q11Edge082_exact q11EdgeS002G007082F00U q11EdgeS002G007082Y q11EdgeS002G007082F00LogArgument q11EdgeS002G007082F00AtanArgument q11EdgeS002G007082F00LogValue q11EdgeS002G007082F00AtanValue q11EdgeS002G007082F00
    q11EdgeS002G007082F00LogArgument_exact q11EdgeS002G007082F00AtanArgument_exact q11EdgeS002G007082F00LogValue_exact q11EdgeS002G007082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F00U = N3.frac (3634975291448502974349) (1255646916662387005000) := rfl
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
  have hInt17 : 0 < (1255646916662387005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255646916662387004999 rfl
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (3634975291448502974349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3634975291448502974349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082F00LogValue.lo = N3.frac (2340530819971) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G007082F00LogValue.hi = N3.frac (585132704993) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2340530819971 : Int) * (2199023255552 : Int) = (2340530819971 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.lo) = N3.frac (2340530819971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (585132704993 : Int) * (549755813888 : Int) = (585132704993 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.hi) = N3.frac (585132704993) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082F00AtanValue.lo = N3.frac (417241722989) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G007082F00AtanValue.hi = N3.frac (834483445979) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2340530819971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (141507564419 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.lo) - (1 : Rat)) = N3.frac (141507564419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3634975291448502974349 : Int) * (141507564419 : Int) * (2761196770502753105802438901760000 : Int) = (514376500216122334463804222088231 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.lo) - (1 : Rat))) = N3.frac (514376500216122334463804222088231) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1078592488477637931954077696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (417241722989 : Int) * (1078592488477637931954077696 : Int) = (250861450972809630142109375 : Int) * 251129383332477401 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082F00AtanValue.lo) = N3.frac (250861450972809630142109375) (1078592488477637931954077696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1078592488477637931954077696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((514376500216122334463804222088231 : Int) * 1078592488477637931954077696 + (250861450972809630142109375 : Int) * 2761196770502753105802438901760000) * (2761196770502753105802438901760000 : Int) = (1156581814706514987627604222088231 : Int) * 2761196770502753105802438901760000 * 1078592488477637931954077696 := rfl
  have hBridge57 : ((q11EdgeS002G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F00AtanValue.lo)) = N3.frac (1156581814706514987627604222088231) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((585132704993 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35376891105 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.hi) - (1 : Rat)) = N3.frac (35376891105) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (138059838525137655290121945088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3634975291448502974349 : Int) * (35376891105 : Int) * (138059838525137655290121945088000 : Int) = (25718825010987865487762636253129 : Int) * 1255646916662387005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.hi) - (1 : Rat))) = N3.frac (25718825010987865487762636253129) (138059838525137655290121945088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (834483445979 : Int) * (2157184976955275863908155392 : Int) = (501722901946220497977265625 : Int) * 251129383332477401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082F00AtanValue.hi) = N3.frac (501722901946220497977265625) (2157184976955275863908155392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (138059838525137655290121945088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (138059838525137655290121945088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25718825010987865487762636253129 : Int) * 2157184976955275863908155392 + (501722901946220497977265625 : Int) * 138059838525137655290121945088000) * (138059838525137655290121945088000 : Int) = (57829090735545977358307636253129 : Int) * 138059838525137655290121945088000 * 2157184976955275863908155392 := rfl
  have hBridge77 : ((q11EdgeS002G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F00AtanValue.hi)) = N3.frac (57829090735545977358307636253129) (138059838525137655290121945088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2761196770502753105802438901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (460552166121 : Int) * 2761196770502753105802438901760000 ≤ (1156581814706514987627604222088231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2727648687194088648996761429344256 rfl
  have hInt80 : (1156581814706514987627604222088231 : Int) * 1099511627776 < ((460552166121 : Int)+1) * 2761196770502753105802438901760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33548083308664456805677472415743 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F00AtanValue.lo))) = N3.frac (460552166121) 1099511627776 := root129_rdn_cert (460552166121 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (138059838525137655290121945088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((460552166124 : Int)-1) * 138059838525137655290121945088000 < (57829090735545977358307636253129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102405978702717718152316509487103 rfl
  have hInt84 : (57829090735545977358307636253129 : Int) * 1099511627776 ≤ (460552166124 : Int) * 138059838525137655290121945088000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35653859822419937137805435600896 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F00AtanValue.hi))) = N3.frac (460552166124) 1099511627776 := root129_rup_cert (460552166124 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082F00.g.lo = N3.frac (460552166121) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (460552166121 : Int) * 1099511627776 = (460552166121 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F00AtanValue.lo))) = q11EdgeS002G007082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082F00.g.hi = N3.frac (115138041531) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (460552166124 : Int) * 274877906944 = (115138041531 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F00AtanValue.hi))) = q11EdgeS002G007082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082F00.l.lo = N3.frac (2340530819971) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2340530819971 : Int) * 2199023255552 = (2340530819971 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.lo) = q11EdgeS002G007082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082F00.l.hi = N3.frac (585132704993) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (585132704993 : Int) * 549755813888 = (585132704993 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F00LogValue.hi) = q11EdgeS002G007082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082F00.a.lo = N3.frac (417241722989) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (417241722989 : Int) * 274877906944 = (417241722989 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G007082F00AtanValue.lo = q11EdgeS002G007082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082F00.a.hi = N3.frac (834483445979) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834483445979 : Int) * 549755813888 = (834483445979 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G007082F00AtanValue.hi = q11EdgeS002G007082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082F00_exact : edge (q11EdgeS002G007082X + frequencyEdge 0) q11EdgeS002G007082Y = q11EdgeS002G007082F00 := by
  rw [q11EdgeS002G007082F00U_exact]
  exact q11EdgeS002G007082F00AtU_exact

end Li2Lean.P0.Q11Data
end
