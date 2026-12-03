/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G006.Coordinates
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
def q11EdgeS000G006082F00U : Rat := ((14532043471396503162309 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082F00LogArgument : Rat := ((211183546007307905086986428226799037198211481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082F00AtanArgument : Rat := ((14532043471396503162309 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082F00U_exact : q11EdgeS000G006082X + frequencyEdge 0 = q11EdgeS000G006082F00U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 2 + (1 : Int) * 5000124275004297205000) * (5000124275004297205000 : Int) = (14532043471396503162309 : Int) * 5000124275004297205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G006082X + frequencyEdge 0) = N3.frac (14532043471396503162309) (5000124275004297205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082F00U = N3.frac (14532043471396503162309) (5000124275004297205000) := rfl
  have hInt9 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532043471396503162309 : Int) * 5000124275004297205000 = (14532043471396503162309 : Int) * 5000124275004297205000 := rfl
  have hBridge12 : (q11EdgeS000G006082X + frequencyEdge 0) = q11EdgeS000G006082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082F00LogArgument_exact : q11EdgeS000G006082F00U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082F00LogArgument := by
  have hBridge1 : q11EdgeS000G006082F00U = N3.frac (14532043471396503162309) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532043471396503162309 : Int) * (14532043471396503162309 : Int) * (25001242765487248743070321215970812025000000 : Int) = (211180287454557730223283928226799037198211481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082F00U * q11EdgeS000G006082F00U) = N3.frac (211180287454557730223283928226799037198211481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00U ^ 2) = (q11EdgeS000G006082F00U * q11EdgeS000G006082F00U) := pow_two q11EdgeS000G006082F00U
  have hBridge8 : (q11EdgeS000G006082F00U ^ 2) = N3.frac (211180287454557730223283928226799037198211481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt10 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11416746910000000 : Int) * (11416746910000000 : Int) * (1000049710619489949722812848638832481 : Int) = (130342110006994548100000000000000 : Int) * 1000024855000859441 * 1000024855000859441 := rfl
  have hBridge14 : (q11EdgeS000G006082Y * q11EdgeS000G006082Y) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G006082Y ^ 2) = (q11EdgeS000G006082Y * q11EdgeS000G006082Y) := pow_two q11EdgeS000G006082Y
  have hBridge16 : (q11EdgeS000G006082Y ^ 2) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := hBridge15.trans hBridge14
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211180287454557730223283928226799037198211481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (211183546007307905086986428226799037198211481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082F00U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (211183546007307905086986428226799037198211481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082F00LogArgument = N3.frac (211183546007307905086986428226799037198211481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211183546007307905086986428226799037198211481 : Int) * 25001242765487248743070321215970812025000000 = (211183546007307905086986428226799037198211481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082F00U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082F00AtanArgument_exact : q11EdgeS000G006082F00U / q11EdgeS000G006082Y = q11EdgeS000G006082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G006082F00U = N3.frac (14532043471396503162309) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532043471396503162309 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (14532043471396503162309 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082F00U / q11EdgeS000G006082Y) = N3.frac (14532043471396503162309) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082F00AtanArgument = N3.frac (14532043471396503162309) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14532043471396503162309 : Int) * 57083734550000000000 = (14532043471396503162309 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082F00U / q11EdgeS000G006082Y) = q11EdgeS000G006082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082F00LogK : Int := 3
def q11EdgeS000G006082F00LogDown : Rat := ((18139626739 : Rat) / 17179869184)
def q11EdgeS000G006082F00LogUp : Rat := ((1160936111297 : Rat) / 1099511627776)
def q11EdgeS000G006082F00LogY : Rat := ((959757555 : Rat) / 35319495923)
theorem q11EdgeS000G006082F00LogK_exact : logRed q11EdgeS000G006082F00LogArgument = q11EdgeS000G006082F00LogK := by
  have hBridge1 : q11EdgeS000G006082F00LogArgument = N3.frac (211183546007307905086986428226799037198211481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9408142620587726316324926388722184733853079 : Int) * 211183546007307905086986428226799037198211481 + (79469846303037603344993391504378177777626905 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082F00LogArgument.num = (211183546007307905086986428226799037198211481 : Int) ∧ q11EdgeS000G006082F00LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (-9408142620587726316324926388722184733853079) (79469846303037603344993391504378177777626905) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211183546007307905086986428226799037198211481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211183546007307905086986428226799037198211481 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211183546007307905086986428226799037198211481 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200009942123897989944562569727766496200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211183546007307905086986428226799037198211481 : Int) * 1 * (200009942123897989944562569727766496200000000 : Int) = (211183546007307905086986428226799037198211481 : Int) * 25001242765487248743070321215970812025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082F00LogArgument / pow2z (3 : Int)) = N3.frac (211183546007307905086986428226799037198211481) (200009942123897989944562569727766496200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200009942123897989944562569727766496200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200009942123897989944562569727766496199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211183546007307905086986428226799037198211481 : Int) * 3 ≤ (4 : Int) * 200009942123897989944562569727766496200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166489130473668244517290994230668873205365557 rfl
  have hBridge42 : (q11EdgeS000G006082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200009942123897989944562569727766496200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200009942123897989944562569727766496199999999 rfl
  have hInt45 : (2 : Int) * 200009942123897989944562569727766496200000000 ≤ (211183546007307905086986428226799037198211481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233530753774127735371834145224864119194634443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G006082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G006082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211183546007307905086986428226799037198211481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G006082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G006082F00LogDown_exact : rdn (q11EdgeS000G006082F00LogArgument / pow2z q11EdgeS000G006082F00LogK) = q11EdgeS000G006082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G006082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F00LogArgument = N3.frac (211183546007307905086986428226799037198211481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200009942123897989944562569727766496200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211183546007307905086986428226799037198211481 : Int) * 1 * (200009942123897989944562569727766496200000000 : Int) = (211183546007307905086986428226799037198211481 : Int) * 25001242765487248743070321215970812025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F00LogArgument / pow2z q11EdgeS000G006082F00LogK) = N3.frac (211183546007307905086986428226799037198211481) (200009942123897989944562569727766496200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200009942123897989944562569727766496200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160936111296 : Int) * 200009942123897989944562569727766496200000000 ≤ (211183546007307905086986428226799037198211481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146744838193578254557917241891918755001696256 rfl
  have hInt18 : (211183546007307905086986428226799037198211481 : Int) * 1099511627776 < ((1160936111296 : Int)+1) * 200009942123897989944562569727766496200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53265103930319735386645327835847741198303743 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082F00LogArgument / pow2z q11EdgeS000G006082F00LogK)) = N3.frac (1160936111296) 1099511627776 := root129_rdn_cert (1160936111296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082F00LogDown = N3.frac (18139626739) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160936111296 : Int) * 17179869184 = (18139626739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082F00LogArgument / pow2z q11EdgeS000G006082F00LogK)) = q11EdgeS000G006082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082F00LogUp_exact : rup (q11EdgeS000G006082F00LogArgument / pow2z q11EdgeS000G006082F00LogK) = q11EdgeS000G006082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G006082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G006082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F00LogArgument = N3.frac (211183546007307905086986428226799037198211481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200009942123897989944562569727766496200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211183546007307905086986428226799037198211481 : Int) * 1 * (200009942123897989944562569727766496200000000 : Int) = (211183546007307905086986428226799037198211481 : Int) * 25001242765487248743070321215970812025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F00LogArgument / pow2z q11EdgeS000G006082F00LogK) = N3.frac (211183546007307905086986428226799037198211481) (200009942123897989944562569727766496200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200009942123897989944562569727766496200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160936111297 : Int)-1) * 200009942123897989944562569727766496200000000 < (211183546007307905086986428226799037198211481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146744838193578254557917241891918755001696255 rfl
  have hInt18 : (211183546007307905086986428226799037198211481 : Int) * 1099511627776 ≤ (1160936111297 : Int) * 200009942123897989944562569727766496200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53265103930319735386645327835847741198303744 rfl
  have hBridge19 : (rup (q11EdgeS000G006082F00LogArgument / pow2z q11EdgeS000G006082F00LogK)) = N3.frac (1160936111297) 1099511627776 := root129_rup_cert (1160936111297 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082F00LogUp = N3.frac (1160936111297) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160936111297 : Int) * 1099511627776 = (1160936111297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082F00LogArgument / pow2z q11EdgeS000G006082F00LogK)) = q11EdgeS000G006082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082F00LogY_exact : logCoordinate q11EdgeS000G006082F00LogDown = q11EdgeS000G006082F00LogY := by
  have hBridge1 : q11EdgeS000G006082F00LogDown = N3.frac (18139626739) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((18139626739 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (959757555 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082F00LogDown - (1 : Rat)) = N3.frac (959757555) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((18139626739 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (35319495923 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082F00LogDown + (1 : Rat)) = N3.frac (35319495923) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (959757555 : Int) * 17179869184 * (35319495923 : Int) = (959757555 : Int) * 17179869184 * (35319495923 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082F00LogDown - (1 : Rat)) / (q11EdgeS000G006082F00LogDown + (1 : Rat))) = N3.frac (959757555) (35319495923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082F00LogDown = ((q11EdgeS000G006082F00LogDown - (1 : Rat)) / (q11EdgeS000G006082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082F00LogDown = N3.frac (959757555) (35319495923) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt23 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (959757555 : Int) * 35319495923 = (959757555 : Int) * 35319495923 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082F00LogDown = q11EdgeS000G006082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082F00LogH0 : Rat := ((232671195687285095392114331346634199240305587822963561679261432644501176164556646261503694369859545040589948 : Rat) / 232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973)
def q11EdgeS000G006082F00LogH1 : Rat := ((186551681875231521554533001562859220757871936931825660111470612494215845347716741359757 : Rat) / 559407073753264547479511264274962370572524998758091077080282378427330474041480448890311)
def q11EdgeS000G006082F00LogH2 : Rat := ((149557031814128064740107226055912325128267280250537999385036261728 : Rat) / 747390735136829388975129811540120855075015860208511134563562014265)
def q11EdgeS000G006082F00LogH3 : Rat := ((17127744373661429161389586373042839375827751 : Rat) / 119825351628945603184872862800156301925440157)
def q11EdgeS000G006082F00LogH4 : Rat := ((13730424925882366043444 : Rat) / 123499212433226548570971)
def q11EdgeS000G006082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082F00LogP1 : Rat := ((921134564379578025 : Rat) / 1247466792254813621929)
def q11EdgeS000G006082F00LogP2 : Rat := ((848488885694754973268791677062900625 : Rat) / 1556173397778514327076270945456575349681041)
def q11EdgeS000G006082F00LogP3 : Rat := ((781572440105351694855245921870459506700676120008765625 : Rat) / 1941274636719037373961376133870443779415625610931197752113148089)
def q11EdgeS000G006082F00LogP4 : Rat := ((719933389147526970716768183618480690097275701705402907960152738625390625 : Rat) / 2421675643953526179564983828030140132348593068216844489525031941243854865980434843681)
def q11EdgeS000G006082F00LogP5 : Rat := ((663155528794720481833605749485384854335913424925961332802033389899876707914829488291015625 : Rat) / 3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649)
def q11EdgeS000G006082F00LogP6 : Rat := ((610855479132233562423398983521561651189222271584660828975842098850228485121131958365100628228826836181640625 : Rat) / 3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921)
theorem q11EdgeS000G006082F00LogH6_exact : hsum (q11EdgeS000G006082F00LogY ^ 2) 6 0 = q11EdgeS000G006082F00LogH6 := by
  have hBridge1 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt2 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge6 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge8 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082F00LogH5_exact : hsum (q11EdgeS000G006082F00LogY ^ 2) 5 1 = q11EdgeS000G006082F00LogH5 := by
  have hBridge1 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt2 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge6 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge8 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (921134564379578025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1247466792254813621929 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH6)) = q11EdgeS000G006082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 5 0 q11EdgeS000G006082F00LogH6 q11EdgeS000G006082F00LogH5 q11EdgeS000G006082F00LogH6_exact hBridge32
theorem q11EdgeS000G006082F00LogH4_exact : hsum (q11EdgeS000G006082F00LogY ^ 2) 4 2 = q11EdgeS000G006082F00LogH4 := by
  have hBridge1 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt2 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge6 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge8 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F00LogH4 = N3.frac (13730424925882366043444) (123499212433226548570971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13722134714802949841219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (921134564379578025 : Int) * (1 : Int) * (13722134714802949841219 : Int) = (921134564379578025 : Int) * 1247466792254813621929 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH5) = N3.frac (921134564379578025) (13722134714802949841219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13722134714802949841219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123499212433226548570971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13722134714802949841219 + (921134564379578025 : Int) * 9) * (123499212433226548570971 : Int) = (13730424925882366043444 : Int) * 9 * 13722134714802949841219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH5)) = N3.frac (13730424925882366043444) (123499212433226548570971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123499212433226548570971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123499212433226548570971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13730424925882366043444 : Int) * 123499212433226548570971 = (13730424925882366043444 : Int) * 123499212433226548570971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH5)) = q11EdgeS000G006082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 4 1 q11EdgeS000G006082F00LogH5 q11EdgeS000G006082F00LogH4 q11EdgeS000G006082F00LogH5_exact hBridge32
theorem q11EdgeS000G006082F00LogH3_exact : hsum (q11EdgeS000G006082F00LogY ^ 2) 3 3 = q11EdgeS000G006082F00LogH3 := by
  have hBridge1 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt2 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge6 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge8 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F00LogH3 = N3.frac (17127744373661429161389586373042839375827751) (119825351628945603184872862800156301925440157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F00LogH4 = N3.frac (13730424925882366043444) (123499212433226548570971) := rfl
  have hInt19 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123499212433226548570971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17117907375563657597838980400022328846491451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (921134564379578025 : Int) * (13730424925882366043444 : Int) * (17117907375563657597838980400022328846491451 : Int) = (1405285442538794792943710431501504190900 : Int) * 1247466792254813621929 * 123499212433226548570971 := rfl
  have hBridge23 : ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH4) = N3.frac (1405285442538794792943710431501504190900) (17117907375563657597838980400022328846491451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17117907375563657597838980400022328846491451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119825351628945603184872862800156301925440157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17117907375563657597838980400022328846491451 + (1405285442538794792943710431501504190900 : Int) * 7) * (119825351628945603184872862800156301925440157 : Int) = (17127744373661429161389586373042839375827751 : Int) * 7 * 17117907375563657597838980400022328846491451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH4)) = N3.frac (17127744373661429161389586373042839375827751) (119825351628945603184872862800156301925440157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119825351628945603184872862800156301925440157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119825351628945603184872862800156301925440157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17127744373661429161389586373042839375827751 : Int) * 119825351628945603184872862800156301925440157 = (17127744373661429161389586373042839375827751 : Int) * 119825351628945603184872862800156301925440157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH4)) = q11EdgeS000G006082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 3 2 q11EdgeS000G006082F00LogH4 q11EdgeS000G006082F00LogH3 q11EdgeS000G006082F00LogH4_exact hBridge32
theorem q11EdgeS000G006082F00LogH2_exact : hsum (q11EdgeS000G006082F00LogY ^ 2) 2 4 = q11EdgeS000G006082F00LogH2 := by
  have hBridge1 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt2 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge6 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge8 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F00LogH2 = N3.frac (149557031814128064740107226055912325128267280250537999385036261728) (747390735136829388975129811540120855075015860208511134563562014265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F00LogH3 = N3.frac (17127744373661429161389586373042839375827751) (119825351628945603184872862800156301925440157) := rfl
  have hInt19 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119825351628945603184872862800156301925440157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149478147027365877795025962308024171015003172041702226912712402853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (921134564379578025 : Int) * (17127744373661429161389586373042839375827751 : Int) * (149478147027365877795025962308024171015003172041702226912712402853 : Int) = (15776957352437389016252749577630822652821641767154494464771775 : Int) * 1247466792254813621929 * 119825351628945603184872862800156301925440157 := rfl
  have hBridge23 : ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH3) = N3.frac (15776957352437389016252749577630822652821641767154494464771775) (149478147027365877795025962308024171015003172041702226912712402853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149478147027365877795025962308024171015003172041702226912712402853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (747390735136829388975129811540120855075015860208511134563562014265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149478147027365877795025962308024171015003172041702226912712402853 + (15776957352437389016252749577630822652821641767154494464771775 : Int) * 5) * (747390735136829388975129811540120855075015860208511134563562014265 : Int) = (149557031814128064740107226055912325128267280250537999385036261728 : Int) * 5 * 149478147027365877795025962308024171015003172041702226912712402853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH3)) = N3.frac (149557031814128064740107226055912325128267280250537999385036261728) (747390735136829388975129811540120855075015860208511134563562014265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (747390735136829388975129811540120855075015860208511134563562014265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (747390735136829388975129811540120855075015860208511134563562014265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149557031814128064740107226055912325128267280250537999385036261728 : Int) * 747390735136829388975129811540120855075015860208511134563562014265 = (149557031814128064740107226055912325128267280250537999385036261728 : Int) * 747390735136829388975129811540120855075015860208511134563562014265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH3)) = q11EdgeS000G006082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 2 3 q11EdgeS000G006082F00LogH3 q11EdgeS000G006082F00LogH2 q11EdgeS000G006082F00LogH3_exact hBridge32
theorem q11EdgeS000G006082F00LogH1_exact : hsum (q11EdgeS000G006082F00LogY ^ 2) 1 5 = q11EdgeS000G006082F00LogH1 := by
  have hBridge1 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt2 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge6 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge8 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F00LogH1 = N3.frac (186551681875231521554533001562859220757871936931825660111470612494215845347716741359757) (559407073753264547479511264274962370572524998758091077080282378427330474041480448890311) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F00LogH2 = N3.frac (149557031814128064740107226055912325128267280250537999385036261728) (747390735136829388975129811540120855075015860208511134563562014265) := rfl
  have hInt19 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (747390735136829388975129811540120855075015860208511134563562014265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186469024584421515826503754758320790190841666252697025693427459475776824680493482963437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (921134564379578025 : Int) * (149557031814128064740107226055912325128267280250537999385036261728 : Int) * (186469024584421515826503754758320790190841666252697025693427459475776824680493482963437 : Int) = (27552430270001909343082268179476855676756893042878139347717672813006889074419465440 : Int) * 1247466792254813621929 * 747390735136829388975129811540120855075015860208511134563562014265 := rfl
  have hBridge23 : ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH2) = N3.frac (27552430270001909343082268179476855676756893042878139347717672813006889074419465440) (186469024584421515826503754758320790190841666252697025693427459475776824680493482963437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186469024584421515826503754758320790190841666252697025693427459475776824680493482963437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559407073753264547479511264274962370572524998758091077080282378427330474041480448890311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186469024584421515826503754758320790190841666252697025693427459475776824680493482963437 + (27552430270001909343082268179476855676756893042878139347717672813006889074419465440 : Int) * 3) * (559407073753264547479511264274962370572524998758091077080282378427330474041480448890311 : Int) = (186551681875231521554533001562859220757871936931825660111470612494215845347716741359757 : Int) * 3 * 186469024584421515826503754758320790190841666252697025693427459475776824680493482963437 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH2)) = N3.frac (186551681875231521554533001562859220757871936931825660111470612494215845347716741359757) (559407073753264547479511264274962370572524998758091077080282378427330474041480448890311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559407073753264547479511264274962370572524998758091077080282378427330474041480448890311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559407073753264547479511264274962370572524998758091077080282378427330474041480448890311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186551681875231521554533001562859220757871936931825660111470612494215845347716741359757 : Int) * 559407073753264547479511264274962370572524998758091077080282378427330474041480448890311 = (186551681875231521554533001562859220757871936931825660111470612494215845347716741359757 : Int) * 559407073753264547479511264274962370572524998758091077080282378427330474041480448890311 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH2)) = q11EdgeS000G006082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 1 4 q11EdgeS000G006082F00LogH2 q11EdgeS000G006082F00LogH1 q11EdgeS000G006082F00LogH2_exact hBridge32
theorem q11EdgeS000G006082F00LogH0_exact : hsum (q11EdgeS000G006082F00LogY ^ 2) 0 6 = q11EdgeS000G006082F00LogH0 := by
  have hBridge1 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt2 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge6 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge8 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F00LogH0 = N3.frac (232671195687285095392114331346634199240305587822963561679261432644501176164556646261503694369859545040589948) (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F00LogH1 = N3.frac (186551681875231521554533001562859220757871936931825660111470612494215845347716741359757) (559407073753264547479511264274962370572524998758091077080282378427330474041480448890311) := rfl
  have hInt19 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559407073753264547479511264274962370572524998758091077080282378427330474041480448890311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (921134564379578025 : Int) * (186551681875231521554533001562859220757871936931825660111470612494215845347716741359757 : Int) * (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 : Int) = (57279734072806336324273345329210071145578044187281586724766205916035253387451754482904096761906792179975 : Int) * 1247466792254813621929 * 559407073753264547479511264274962370572524998758091077080282378427330474041480448890311 := rfl
  have hBridge23 : ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH1) = N3.frac (57279734072806336324273345329210071145578044187281586724766205916035253387451754482904096761906792179975) (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 + (57279734072806336324273345329210071145578044187281586724766205916035253387451754482904096761906792179975 : Int) * 1) * (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 : Int) = (232671195687285095392114331346634199240305587822963561679261432644501176164556646261503694369859545040589948 : Int) * 1 * 232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH1)) = N3.frac (232671195687285095392114331346634199240305587822963561679261432644501176164556646261503694369859545040589948) (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232671195687285095392114331346634199240305587822963561679261432644501176164556646261503694369859545040589948 : Int) * 232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 = (232671195687285095392114331346634199240305587822963561679261432644501176164556646261503694369859545040589948 : Int) * 232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082F00LogY ^ 2) * q11EdgeS000G006082F00LogH1)) = q11EdgeS000G006082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 0 5 q11EdgeS000G006082F00LogH1 q11EdgeS000G006082F00LogH0 q11EdgeS000G006082F00LogH1_exact hBridge32
theorem q11EdgeS000G006082F00LogP0_exact : (q11EdgeS000G006082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082F00LogP0 := by
  have hBridge1 : q11EdgeS000G006082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082F00LogP1_exact : (q11EdgeS000G006082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082F00LogP1 := by
  have hBridge1 : q11EdgeS000G006082F00LogP1 = N3.frac (921134564379578025) (1247466792254813621929) := rfl
  have hBridge2 : q11EdgeS000G006082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt4 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge8 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge10 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (921134564379578025 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 1 * 1247466792254813621929 := rfl
  have hBridge15 : (q11EdgeS000G006082F00LogP0 * (q11EdgeS000G006082F00LogY ^ 2)) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (921134564379578025 : Int) * 1247466792254813621929 = (921134564379578025 : Int) * 1247466792254813621929 := rfl
  have hBridge19 : (q11EdgeS000G006082F00LogP0 * (q11EdgeS000G006082F00LogY ^ 2)) = q11EdgeS000G006082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 0 q11EdgeS000G006082F00LogP0 q11EdgeS000G006082F00LogP1 q11EdgeS000G006082F00LogP0_exact hBridge19
theorem q11EdgeS000G006082F00LogP2_exact : (q11EdgeS000G006082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082F00LogP2 := by
  have hBridge1 : q11EdgeS000G006082F00LogP2 = N3.frac (848488885694754973268791677062900625) (1556173397778514327076270945456575349681041) := rfl
  have hBridge2 : q11EdgeS000G006082F00LogP1 = N3.frac (921134564379578025) (1247466792254813621929) := rfl
  have hBridge3 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt4 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge8 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge10 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge9.trans hBridge8
  have hInt11 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1556173397778514327076270945456575349681041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (921134564379578025 : Int) * (921134564379578025 : Int) * (1556173397778514327076270945456575349681041 : Int) = (848488885694754973268791677062900625 : Int) * 1247466792254813621929 * 1247466792254813621929 := rfl
  have hBridge15 : (q11EdgeS000G006082F00LogP1 * (q11EdgeS000G006082F00LogY ^ 2)) = N3.frac (848488885694754973268791677062900625) (1556173397778514327076270945456575349681041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1556173397778514327076270945456575349681041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1556173397778514327076270945456575349681041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (848488885694754973268791677062900625 : Int) * 1556173397778514327076270945456575349681041 = (848488885694754973268791677062900625 : Int) * 1556173397778514327076270945456575349681041 := rfl
  have hBridge19 : (q11EdgeS000G006082F00LogP1 * (q11EdgeS000G006082F00LogY ^ 2)) = q11EdgeS000G006082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 1 q11EdgeS000G006082F00LogP1 q11EdgeS000G006082F00LogP2 q11EdgeS000G006082F00LogP1_exact hBridge19
theorem q11EdgeS000G006082F00LogP3_exact : (q11EdgeS000G006082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082F00LogP3 := by
  have hBridge1 : q11EdgeS000G006082F00LogP3 = N3.frac (781572440105351694855245921870459506700676120008765625) (1941274636719037373961376133870443779415625610931197752113148089) := rfl
  have hBridge2 : q11EdgeS000G006082F00LogP2 = N3.frac (848488885694754973268791677062900625) (1556173397778514327076270945456575349681041) := rfl
  have hBridge3 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt4 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge8 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge10 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge9.trans hBridge8
  have hInt11 : (1556173397778514327076270945456575349681041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1941274636719037373961376133870443779415625610931197752113148089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (848488885694754973268791677062900625 : Int) * (921134564379578025 : Int) * (1941274636719037373961376133870443779415625610931197752113148089 : Int) = (781572440105351694855245921870459506700676120008765625 : Int) * 1556173397778514327076270945456575349681041 * 1247466792254813621929 := rfl
  have hBridge15 : (q11EdgeS000G006082F00LogP2 * (q11EdgeS000G006082F00LogY ^ 2)) = N3.frac (781572440105351694855245921870459506700676120008765625) (1941274636719037373961376133870443779415625610931197752113148089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1941274636719037373961376133870443779415625610931197752113148089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1941274636719037373961376133870443779415625610931197752113148089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (781572440105351694855245921870459506700676120008765625 : Int) * 1941274636719037373961376133870443779415625610931197752113148089 = (781572440105351694855245921870459506700676120008765625 : Int) * 1941274636719037373961376133870443779415625610931197752113148089 := rfl
  have hBridge19 : (q11EdgeS000G006082F00LogP2 * (q11EdgeS000G006082F00LogY ^ 2)) = q11EdgeS000G006082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 2 q11EdgeS000G006082F00LogP2 q11EdgeS000G006082F00LogP3 q11EdgeS000G006082F00LogP2_exact hBridge19
theorem q11EdgeS000G006082F00LogP4_exact : (q11EdgeS000G006082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082F00LogP4 := by
  have hBridge1 : q11EdgeS000G006082F00LogP4 = N3.frac (719933389147526970716768183618480690097275701705402907960152738625390625) (2421675643953526179564983828030140132348593068216844489525031941243854865980434843681) := rfl
  have hBridge2 : q11EdgeS000G006082F00LogP3 = N3.frac (781572440105351694855245921870459506700676120008765625) (1941274636719037373961376133870443779415625610931197752113148089) := rfl
  have hBridge3 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt4 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge8 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge10 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge9.trans hBridge8
  have hInt11 : (1941274636719037373961376133870443779415625610931197752113148089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2421675643953526179564983828030140132348593068216844489525031941243854865980434843681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (781572440105351694855245921870459506700676120008765625 : Int) * (921134564379578025 : Int) * (2421675643953526179564983828030140132348593068216844489525031941243854865980434843681 : Int) = (719933389147526970716768183618480690097275701705402907960152738625390625 : Int) * 1941274636719037373961376133870443779415625610931197752113148089 * 1247466792254813621929 := rfl
  have hBridge15 : (q11EdgeS000G006082F00LogP3 * (q11EdgeS000G006082F00LogY ^ 2)) = N3.frac (719933389147526970716768183618480690097275701705402907960152738625390625) (2421675643953526179564983828030140132348593068216844489525031941243854865980434843681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2421675643953526179564983828030140132348593068216844489525031941243854865980434843681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2421675643953526179564983828030140132348593068216844489525031941243854865980434843681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (719933389147526970716768183618480690097275701705402907960152738625390625 : Int) * 2421675643953526179564983828030140132348593068216844489525031941243854865980434843681 = (719933389147526970716768183618480690097275701705402907960152738625390625 : Int) * 2421675643953526179564983828030140132348593068216844489525031941243854865980434843681 := rfl
  have hBridge19 : (q11EdgeS000G006082F00LogP3 * (q11EdgeS000G006082F00LogY ^ 2)) = q11EdgeS000G006082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 3 q11EdgeS000G006082F00LogP3 q11EdgeS000G006082F00LogP4 q11EdgeS000G006082F00LogP3_exact hBridge19
theorem q11EdgeS000G006082F00LogP5_exact : (q11EdgeS000G006082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082F00LogP5 := by
  have hBridge1 : q11EdgeS000G006082F00LogP5 = N3.frac (663155528794720481833605749485384854335913424925961332802033389899876707914829488291015625) (3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649) := rfl
  have hBridge2 : q11EdgeS000G006082F00LogP4 = N3.frac (719933389147526970716768183618480690097275701705402907960152738625390625) (2421675643953526179564983828030140132348593068216844489525031941243854865980434843681) := rfl
  have hBridge3 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt4 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge8 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge10 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge9.trans hBridge8
  have hInt11 : (2421675643953526179564983828030140132348593068216844489525031941243854865980434843681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (719933389147526970716768183618480690097275701705402907960152738625390625 : Int) * (921134564379578025 : Int) * (3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649 : Int) = (663155528794720481833605749485384854335913424925961332802033389899876707914829488291015625 : Int) * 2421675643953526179564983828030140132348593068216844489525031941243854865980434843681 * 1247466792254813621929 := rfl
  have hBridge15 : (q11EdgeS000G006082F00LogP4 * (q11EdgeS000G006082F00LogY ^ 2)) = N3.frac (663155528794720481833605749485384854335913424925961332802033389899876707914829488291015625) (3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (663155528794720481833605749485384854335913424925961332802033389899876707914829488291015625 : Int) * 3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649 = (663155528794720481833605749485384854335913424925961332802033389899876707914829488291015625 : Int) * 3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649 := rfl
  have hBridge19 : (q11EdgeS000G006082F00LogP4 * (q11EdgeS000G006082F00LogY ^ 2)) = q11EdgeS000G006082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 4 q11EdgeS000G006082F00LogP4 q11EdgeS000G006082F00LogP5 q11EdgeS000G006082F00LogP4_exact hBridge19
theorem q11EdgeS000G006082F00LogP6_exact : (q11EdgeS000G006082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082F00LogP6 := by
  have hBridge1 : q11EdgeS000G006082F00LogP6 = N3.frac (610855479132233562423398983521561651189222271584660828975842098850228485121131958365100628228826836181640625) (3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921) := rfl
  have hBridge2 : q11EdgeS000G006082F00LogP5 = N3.frac (663155528794720481833605749485384854335913424925961332802033389899876707914829488291015625) (3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649) := rfl
  have hBridge3 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hInt4 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge8 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge10 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge9.trans hBridge8
  have hInt11 : (3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (663155528794720481833605749485384854335913424925961332802033389899876707914829488291015625 : Int) * (921134564379578025 : Int) * (3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921 : Int) = (610855479132233562423398983521561651189222271584660828975842098850228485121131958365100628228826836181640625 : Int) * 3020959947444315442282987766250714145054026101023068572630346317384222609235963565026244029520748548680649 * 1247466792254813621929 := rfl
  have hBridge15 : (q11EdgeS000G006082F00LogP5 * (q11EdgeS000G006082F00LogY ^ 2)) = N3.frac (610855479132233562423398983521561651189222271584660828975842098850228485121131958365100628228826836181640625) (3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (610855479132233562423398983521561651189222271584660828975842098850228485121131958365100628228826836181640625 : Int) * 3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921 = (610855479132233562423398983521561651189222271584660828975842098850228485121131958365100628228826836181640625 : Int) * 3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921 := rfl
  have hBridge19 : (q11EdgeS000G006082F00LogP5 * (q11EdgeS000G006082F00LogY ^ 2)) = q11EdgeS000G006082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00LogY ^ 2) 5 q11EdgeS000G006082F00LogP5 q11EdgeS000G006082F00LogP6 q11EdgeS000G006082F00LogP5_exact hBridge19
def q11EdgeS000G006082F00LogPositive : QI := ⟨((2346140228439 : Rat) / 1099511627776), ((2346140228441 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082F00LogPositive_exact : logPos q11EdgeS000G006082F00LogArgument q11EdgeS000G006082F00LogK = q11EdgeS000G006082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082F00LogArgument q11EdgeS000G006082F00LogK q11EdgeS000G006082F00LogDown q11EdgeS000G006082F00LogUp q11EdgeS000G006082F00LogY q11EdgeS000G006082F00LogH0 q11EdgeS000G006082F00LogP6 q11EdgeS000G006082F00LogPositive
    q11EdgeS000G006082F00LogDown_exact q11EdgeS000G006082F00LogUp_exact q11EdgeS000G006082F00LogY_exact q11EdgeS000G006082F00LogH0_exact q11EdgeS000G006082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F00LogDown = N3.frac (18139626739) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G006082F00LogUp = N3.frac (1160936111297) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082F00LogY = N3.frac (959757555) (35319495923) := rfl
  have hBridge7 : q11EdgeS000G006082F00LogH0 = N3.frac (232671195687285095392114331346634199240305587822963561679261432644501176164556646261503694369859545040589948) (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973) := rfl
  have hBridge8 : q11EdgeS000G006082F00LogP6 = N3.frac (610855479132233562423398983521561651189222271584660828975842098850228485121131958365100628228826836181640625) (3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (18139626739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18139626738 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (35319495923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35319495922 rfl
  have hInt15 : (0 : Int) * 35319495923 ≤ (959757555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 959757555 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G006082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (959757555 : Int) * (232671195687285095392114331346634199240305587822963561679261432644501176164556646261503694369859545040589948 : Int) * (8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079 : Int) = (223307937891755287741477416933705496542258548421805280811379646800683633030319164474940676331883662641568984250057140 : Int) * 35319495923 * 232613915953212289055790058001304989169160009778776280092536666438585140911169194507020790273097638248409973 := rfl
  have hBridge21 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogH0) = N3.frac (223307937891755287741477416933705496542258548421805280811379646800683633030319164474940676331883662641568984250057140) (8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (223307937891755287741477416933705496542258548421805280811379646800683633030319164474940676331883662641568984250057140 : Int) * (8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079 : Int) = (446615875783510575482954833867410993084517096843610561622759293601367266060638328949881352663767325283137968500114280 : Int) * 1 * 8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogH0)) = N3.frac (446615875783510575482954833867410993084517096843610561622759293601367266060638328949881352663767325283137968500114280) (8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (133103188001781449738218920656776765947798846254533475515795278063842503749653893110384104637644808872565424336646810623286338850936718083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (959757555 : Int) * (610855479132233562423398983521561651189222271584660828975842098850228485121131958365100628228826836181640625 : Int) * (133103188001781449738218920656776765947798846254533475515795278063842503749653893110384104637644808872565424336646810623286338850936718083 : Int) = (586273161110306005560421283214139300127130809727640052722127366858563602071211487192850776277862824812076942138671875 : Int) * 35319495923 * 3768547215168630529331547409830137907537510306911564342480587277769980753347737779671598758724017842562498576252594346044351921 := rfl
  have hBridge31 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) = N3.frac (586273161110306005560421283214139300127130809727640052722127366858563602071211487192850776277862824812076942138671875) (133103188001781449738218920656776765947798846254533475515795278063842503749653893110384104637644808872565424336646810623286338850936718083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (35319495923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (959757555 : Int) * (959757555 : Int) * (1247466792254813621929 : Int) = (921134564379578025 : Int) * 35319495923 * 35319495923 := rfl
  have hBridge36 : (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) = N3.frac (921134564379578025) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G006082F00LogY ^ 2) = (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogY) := pow_two q11EdgeS000G006082F00LogY
  have hBridge38 : (q11EdgeS000G006082F00LogY ^ 2) = N3.frac (921134564379578025) (1247466792254813621929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1247466792254813621929 - (921134564379578025 : Int) * 1) * (1247466792254813621929 : Int) = (1246545657690434043904 : Int) * 1 * 1247466792254813621929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2)) = N3.frac (1246545657690434043904) (1247466792254813621929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (133103188001781449738218920656776765947798846254533475515795278063842503749653893110384104637644808872565424336646810623286338850936718083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1247466792254813621929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (133004904065199905893568794873805874403358481784878209909900480201006317228995563847435414036921769216709633090859282558868563414543761408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1246545657690434043904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (586273161110306005560421283214139300127130809727640052722127366858563602071211487192850776277862824812076942138671875 : Int) * 1247466792254813621929 * (133004904065199905893568794873805874403358481784878209909900480201006317228995563847435414036921769216709633090859282558868563414543761408 : Int) = (586273161110306005560421283214139300127130809727640052722127366858563602071211487192850776277862824812076942138671875 : Int) * 133103188001781449738218920656776765947798846254533475515795278063842503749653893110384104637644808872565424336646810623286338850936718083 * (1246545657690434043904 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) / ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2))) = N3.frac (586273161110306005560421283214139300127130809727640052722127366858563602071211487192850776277862824812076942138671875) (133004904065199905893568794873805874403358481784878209909900480201006317228995563847435414036921769216709633090859282558868563414543761408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (133004904065199905893568794873805874403358481784878209909900480201006317228995563847435414036921769216709633090859282558868563414543761408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (66502452032599952946784397436902937201679240892439104954950240100503158614497781923717707018460884608354816545429641279434281707271880704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (586273161110306005560421283214139300127130809727640052722127366858563602071211487192850776277862824812076942138671875 : Int) * (66502452032599952946784397436902937201679240892439104954950240100503158614497781923717707018460884608354816545429641279434281707271880704 : Int) = (586273161110306005560421283214139300127130809727640052722127366858563602071211487192850776277862824812076942138671875 : Int) * 1 * 133004904065199905893568794873805874403358481784878209909900480201006317228995563847435414036921769216709633090859282558868563414543761408 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) / ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2)))) = N3.frac (586273161110306005560421283214139300127130809727640052722127366858563602071211487192850776277862824812076942138671875) (66502452032599952946784397436902937201679240892439104954950240100503158614497781923717707018460884608354816545429641279434281707271880704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G006082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G006082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G006082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G006082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160936111297 : Int) * 17179869184 - (18139626739 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge70 : (q11EdgeS000G006082F00LogUp - q11EdgeS000G006082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160936111296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (18139626739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 17179869184 * (1160936111296 : Int) = (1 : Int) * 1099511627776 * (18139626739 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G006082F00LogUp - q11EdgeS000G006082F00LogDown) / q11EdgeS000G006082F00LogDown) = N3.frac (1) (1160936111296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (66502452032599952946784397436902937201679240892439104954950240100503158614497781923717707018460884608354816545429641279434281707271880704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((446615875783510575482954833867410993084517096843610561622759293601367266060638328949881352663767325283137968500114280 : Int) * 66502452032599952946784397436902937201679240892439104954950240100503158614497781923717707018460884608354816545429641279434281707271880704 - (586273161110306005560421283214139300127130809727640052722127366858563602071211487192850776277862824812076942138671875 : Int) * 8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079) * (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 : Int) = (278363540306772692590248854972918653088659005555900709597681679711220987127317513176866194622892773811574673616704057045459691368590940185 : Int) * 8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079 * 66502452032599952946784397436902937201679240892439104954950240100503158614497781923717707018460884608354816545429641279434281707271880704 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) / ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2))))) = N3.frac (278363540306772692590248854972918653088659005555900709597681679711220987127317513176866194622892773811574673616704057045459691368590940185) (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G006082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((278363540306772692590248854972918653088659005555900709597681679711220987127317513176866194622892773811574673616704057045459691368590940185 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208) * (2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000 : Int) = (5210178645410067799972130822007083750393150614899365343086717755725340343131859420102732819102924245493727690049179290330200805952211402849463003311656429 : Int) * 5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) / ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2))))) + ((q11EdgeS000G006082F00LogK : Rat) * L2.lo)) = N3.frac (5210178645410067799972130822007083750393150614899365343086717755725340343131859420102732819102924245493727690049179290330200805952211402849463003311656429) (2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (66502452032599952946784397436902937201679240892439104954950240100503158614497781923717707018460884608354816545429641279434281707271880704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((446615875783510575482954833867410993084517096843610561622759293601367266060638328949881352663767325283137968500114280 : Int) * 66502452032599952946784397436902937201679240892439104954950240100503158614497781923717707018460884608354816545429641279434281707271880704 + (586273161110306005560421283214139300127130809727640052722127366858563602071211487192850776277862824812076942138671875 : Int) * 8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079) * (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 : Int) = (278363540306772692680534921783905777944963883170878161817259824409277555246525127673084989341859342839273693163494932066519540457946408935 : Int) * 8215806256142546102059474473121025093639706122716128956657454853005618814300420870553914796926910090695644902606040079 * 66502452032599952946784397436902937201679240892439104954950240100503158614497781923717707018460884608354816545429641279434281707271880704 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) / ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2))))) = N3.frac (278363540306772692680534921783905777944963883170878161817259824409277555246525127673084989341859342839273693163494932066519540457946408935) (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160936111296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((278363540306772692680534921783905777944963883170878161817259824409277555246525127673084989341859342839273693163494932066519540457946408935 : Int) * 1160936111296 + (1 : Int) * 5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208) * (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 : Int) = (278363540311183520078085476111720493083589087399275396242774416479347851505057080187042814936617457021470138181228705659809796371867690983 : Int) * 5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 * 1160936111296 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) / ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2))))) + ((q11EdgeS000G006082F00LogUp - q11EdgeS000G006082F00LogDown) / q11EdgeS000G006082F00LogDown)) = N3.frac (278363540311183520078085476111720493083589087399275396242774416479347851505057080187042814936617457021470138181228705659809796371867690983) (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G006082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((278363540311183520078085476111720493083589087399275396242774416479347851505057080187042814936617457021470138181228705659809796371867690983 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208) * (2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000 : Int) = (5210178645412171046424080269428316178526942193979612871705854871878237366152762565164889901638512353000610479129698543564530061831265948220303704927171091 : Int) * 5120688806510196376902398602641526164529301548717811081531168487738743213316329208126263440421488114843320873998082378516439691459934814208 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) / ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2))))) + ((q11EdgeS000G006082F00LogUp - q11EdgeS000G006082F00LogDown) / q11EdgeS000G006082F00LogDown)) + ((q11EdgeS000G006082F00LogK : Rat) * L2.hi)) = N3.frac (5210178645412171046424080269428316178526942193979612871705854871878237366152762565164889901638512353000610479129698543564530061831265948220303704927171091) (2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346140228439 : Int) * 2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000 ≤ (5210178645410067799972130822007083750393150614899365343086717755725340343131859420102732819102924245493727690049179290330200805952211402849463003311656429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1152058628506039959918477564276986622011635375446696533922756788751744442598317168978001041261874299313386589724895114665081074726095458689038884645371904 rfl
  have hInt114 : (5210178645410067799972130822007083750393150614899365343086717755725340343131859420102732819102924245493727690049179290330200805952211402849463003311656429 : Int) * 1099511627776 < ((2346140228439 : Int)+1) * 2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289676070032833892287942667848069723226717184938917423258777257296774316803161220822196293228657676834894924441976136687438767164208541310961115354628095 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) / ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2))))) + ((q11EdgeS000G006082F00LogK : Rat) * L2.lo))) = N3.frac (2346140228439) 1099511627776 := root129_rdn_cert (2346140228439 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346140228441 : Int)-1) * 2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000 < (5210178645412171046424080269428316178526942193979612871705854871878237366152762565164889901638512353000610479129698543564530061831265948220303704927171091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022867859964199610295049933574047302017671936089678702551411422520987584127029295689465241131322868725707530543336758430642197420496857557477796259823615 rfl
  have hInt118 : (5210178645412171046424080269428316178526942193979612871705854871878237366152762565164889901638512353000610479129698543564530061831265948220303704927171091 : Int) * 1099511627776 ≤ (2346140228441 : Int) * 2441734698538873852206420232125056345238352560385613957181534046048518759401478389800197334490531976148281514166871251352519841890304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1418866838574674241911370298551009043220680624295935254630122623527531175274449094110732093359209107422573983623534492921877644469807142442522203740176384 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) / ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2))))) + ((q11EdgeS000G006082F00LogUp - q11EdgeS000G006082F00LogDown) / q11EdgeS000G006082F00LogDown)) + ((q11EdgeS000G006082F00LogK : Rat) * L2.hi))) = N3.frac (2346140228441) 1099511627776 := root129_rup_cert (2346140228441 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G006082F00LogPositive.lo = N3.frac (2346140228439) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G006082F00LogPositive.hi = N3.frac (2346140228441) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346140228439 : Int) * 1099511627776 = (2346140228439 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) / ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2))))) + ((q11EdgeS000G006082F00LogK : Rat) * L2.lo))) = q11EdgeS000G006082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346140228441 : Int) * 1099511627776 = (2346140228441 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082F00LogY * q11EdgeS000G006082F00LogP6) / ((1 : Rat) - (q11EdgeS000G006082F00LogY ^ 2))))) + ((q11EdgeS000G006082F00LogUp - q11EdgeS000G006082F00LogDown) / q11EdgeS000G006082F00LogDown)) + ((q11EdgeS000G006082F00LogK : Rat) * L2.hi))) = q11EdgeS000G006082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G006082F00LogValue : QI := ⟨((2346140228439 : Rat) / 1099511627776), ((2346140228441 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082F00LogValue_exact : logI q11EdgeS000G006082F00LogArgument = q11EdgeS000G006082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082F00LogArgument q11EdgeS000G006082F00LogK q11EdgeS000G006082F00LogPositive q11EdgeS000G006082F00LogValue q11EdgeS000G006082F00LogK_exact q11EdgeS000G006082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F00LogArgument = N3.frac (211183546007307905086986428226799037198211481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (211183546007307905086986428226799037198211481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211183546007307905086986428226799037198211480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082F00LogPositive.lo = N3.frac (2346140228439) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G006082F00LogPositive.hi = N3.frac (2346140228441) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G006082F00LogValue.lo = N3.frac (2346140228439) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G006082F00LogValue.hi = N3.frac (2346140228441) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2346140228439 : Int) * 1099511627776 = (2346140228439 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G006082F00LogPositive.lo = q11EdgeS000G006082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2346140228441 : Int) * 1099511627776 = (2346140228441 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G006082F00LogPositive.hi = q11EdgeS000G006082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082F00AtanMagnitude : Rat := ((14532043471396503162309 : Rat) / 57083734550000000000)
def q11EdgeS000G006082F00AtanReduced : Rat := ((57083734550000000000 : Rat) / 14532043471396503162309)
def q11EdgeS000G006082F00AtanRatio : Rat := ((57083734550000000000 : Rat) / 14532043471396503162309)
def q11EdgeS000G006082F00AtanDown : Rat := ((4319022993 : Rat) / 1099511627776)
def q11EdgeS000G006082F00AtanUp : Rat := ((2159511497 : Rat) / 549755813888)
def q11EdgeS000G006082F00AtanIndex : Nat := 0
theorem q11EdgeS000G006082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082F00AtanArgument = q11EdgeS000G006082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082F00AtanArgument = N3.frac (14532043471396503162309) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (14532043471396503162309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532043471396503162309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082F00AtanMagnitude = N3.frac (14532043471396503162309) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532043471396503162309 : Int) * 57083734550000000000 = (14532043471396503162309 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082F00AtanArgument = q11EdgeS000G006082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082F00AtanMagnitude = q11EdgeS000G006082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G006082F00AtanMagnitude = N3.frac (14532043471396503162309) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (14532043471396503162309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14474959736846503162308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14532043471396503162309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532043471396503162309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (14532043471396503162309 : Int) = (57083734550000000000 : Int) * 1 * (14532043471396503162309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082F00AtanMagnitude) = N3.frac (57083734550000000000) (14532043471396503162309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082F00AtanReduced = N3.frac (57083734550000000000) (14532043471396503162309) := rfl
  have hInt14 : (14532043471396503162309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14532043471396503162309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 14532043471396503162309 = (57083734550000000000 : Int) * 14532043471396503162309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082F00AtanMagnitude) = q11EdgeS000G006082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082F00AtanIndex_exact : atIdx q11EdgeS000G006082F00AtanReduced = q11EdgeS000G006082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G006082F00AtanReduced = N3.frac (57083734550000000000) (14532043471396503162309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14532043471396503162309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14532043471396503162308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 14532043471396503162309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14075373594996503162308 rfl
  have hBridge13 : q11EdgeS000G006082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082F00AtanIndex]
theorem q11EdgeS000G006082F00AtanRatio_exact : (q11EdgeS000G006082F00AtanReduced - (q11EdgeS000G006082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082F00AtanReduced * ((q11EdgeS000G006082F00AtanIndex : Rat) / 4)) = q11EdgeS000G006082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G006082F00AtanReduced = N3.frac (57083734550000000000) (14532043471396503162309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14532043471396503162309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14532043471396503162309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 14532043471396503162309) * (14532043471396503162309 : Int) = (57083734550000000000 : Int) * 14532043471396503162309 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082F00AtanReduced - ((q11EdgeS000G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (14532043471396503162309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14532043471396503162309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14532043471396503162309 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082F00AtanReduced * ((q11EdgeS000G006082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082F00AtanReduced * ((q11EdgeS000G006082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14532043471396503162309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14532043471396503162309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (14532043471396503162309 : Int) = (57083734550000000000 : Int) * 14532043471396503162309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082F00AtanReduced - ((q11EdgeS000G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082F00AtanReduced * ((q11EdgeS000G006082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (14532043471396503162309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082F00AtanRatio = N3.frac (57083734550000000000) (14532043471396503162309) := rfl
  have hInt35 : (14532043471396503162309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14532043471396503162309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 14532043471396503162309 = (57083734550000000000 : Int) * 14532043471396503162309 := rfl
  have hBridge38 : ((q11EdgeS000G006082F00AtanReduced - ((q11EdgeS000G006082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082F00AtanReduced * ((q11EdgeS000G006082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082F00AtanDown_exact : rdn q11EdgeS000G006082F00AtanRatio = q11EdgeS000G006082F00AtanDown := by
  have hBridge1 : q11EdgeS000G006082F00AtanRatio = N3.frac (57083734550000000000) (14532043471396503162309) := rfl
  have hInt2 : 0 < (14532043471396503162309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4319022993 : Int) * 14532043471396503162309 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6366555882990218029163 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((4319022993 : Int)+1) * 14532043471396503162309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8165487588406285133145 rfl
  have hBridge5 : (rdn q11EdgeS000G006082F00AtanRatio) = N3.frac (4319022993) 1099511627776 := root129_rdn_cert (4319022993 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4319022993 : Int) * 1099511627776 = (4319022993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082F00AtanRatio) = q11EdgeS000G006082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082F00AtanUp_exact : rup q11EdgeS000G006082F00AtanRatio = q11EdgeS000G006082F00AtanUp := by
  have hBridge1 : q11EdgeS000G006082F00AtanRatio = N3.frac (57083734550000000000) (14532043471396503162309) := rfl
  have hInt2 : 0 < (14532043471396503162309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4319022994 : Int)-1) * 14532043471396503162309 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6366555882990218029162 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (4319022994 : Int) * 14532043471396503162309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8165487588406285133146 rfl
  have hBridge5 : (rup q11EdgeS000G006082F00AtanRatio) = N3.frac (4319022994) 1099511627776 := root129_rup_cert (4319022994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082F00AtanUp = N3.frac (2159511497) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4319022994 : Int) * 549755813888 = (2159511497 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082F00AtanRatio) = q11EdgeS000G006082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082F00AtanH0 : Rat := ((994161089718425290065463182149927382455950837045116334890384323628724380720579161540706705737238142299278926798630755811837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G006082F00AtanH1 : Rat := ((822347395455195985863350253164161084540428699496375468355180828254864031396844009915288000230018281 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G006082F00AtanH2 : Rat := ((136045724552342175118969435739034645672651989721870926602217168704889159357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G006082F00AtanH3 : Rat := ((16076325074574279937840093720057388910873041468871 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G006082F00AtanH4 : Rat := ((13298016130124394357665495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G006082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082F00AtanP1 : Rat := ((18653959614062678049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G006082F00AtanP2 : Rat := ((347970209283081416585464554709826446401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G006082F00AtanP3 : Rat := ((6491022230863538732287150814885329180161255332003017751649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G006082F00AtanP4 : Rat := ((121083266548511480466655423344973812488669559562461731854986324318271725852801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G006082F00AtanP5 : Rat := ((2258682364134719591354147804180965859541782809192210299042476593345178550066180089607130427865249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G006082F00AtanP6 : Rat := ((42133369601564671116229528507726672743828910051242645862195128250342950835552642593857109116728115191761015042219201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G006082F00AtanH6_exact : hsum (-q11EdgeS000G006082F00AtanDown ^ 2) 6 0 = q11EdgeS000G006082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge8 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (-18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082F00AtanH5_exact : hsum (-q11EdgeS000G006082F00AtanDown ^ 2) 5 1 = q11EdgeS000G006082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge8 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (-18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18653959614062678049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH6)) = q11EdgeS000G006082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F00AtanDown ^ 2) 5 0 q11EdgeS000G006082F00AtanH6 q11EdgeS000G006082F00AtanH5 q11EdgeS000G006082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f47541a33a15646c : q11EdgeS000G006082F00AtanH4 = N3.frac (13298016130124394357665495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanH4_exact : hsum (-q11EdgeS000G006082F00AtanDown ^ 2) 4 2 = q11EdgeS000G006082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge8 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (-18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F00AtanH4 = N3.frac (13298016130124394357665495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f47541a33a15646c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18653959614062678049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18653959614062678049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH5) = N3.frac (-18653959614062678049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18653959614062678049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298016130124394357665495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH5)) = N3.frac (13298016130124394357665495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298016130124394357665495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298016130124394357665495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH5)) = q11EdgeS000G006082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F00AtanDown ^ 2) 4 1 q11EdgeS000G006082F00AtanH5 q11EdgeS000G006082F00AtanH4 q11EdgeS000G006082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d84a408c83e6be48 : q11EdgeS000G006082F00AtanH3 = N3.frac (16076325074574279937840093720057388910873041468871) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanH3_exact : hsum (-q11EdgeS000G006082F00AtanDown ^ 2) 3 3 = q11EdgeS000G006082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge8 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (-18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F00AtanH3 = N3.frac (16076325074574279937840093720057388910873041468871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d84a408c83e6be48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F00AtanH4 = N3.frac (13298016130124394357665495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f47541a33a15646c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18653959614062678049 : Int) * (13298016130124394357665495 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-27562295093166057205634260246329334602357695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH4) = N3.frac (-27562295093166057205634260246329334602357695) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-27562295093166057205634260246329334602357695 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076325074574279937840093720057388910873041468871 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH4)) = N3.frac (16076325074574279937840093720057388910873041468871) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076325074574279937840093720057388910873041468871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076325074574279937840093720057388910873041468871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH4)) = q11EdgeS000G006082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F00AtanDown ^ 2) 3 2 q11EdgeS000G006082F00AtanH4 q11EdgeS000G006082F00AtanH3 q11EdgeS000G006082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2b59759ff132d6b6 : q11EdgeS000G006082F00AtanH2 = N3.frac (136045724552342175118969435739034645672651989721870926602217168704889159357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanH2_exact : hsum (-q11EdgeS000G006082F00AtanDown ^ 2) 2 4 = q11EdgeS000G006082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge8 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (-18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F00AtanH2 = N3.frac (136045724552342175118969435739034645672651989721870926602217168704889159357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b59759ff132d6b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F00AtanH3 = N3.frac (16076325074574279937840093720057388910873041468871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d84a408c83e6be48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-18653959614062678049 : Int) * (16076325074574279937840093720057388910873041468871 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-299887118683651788894363634016009212854067510346634629301758928512679 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH3) = N3.frac (-299887118683651788894363634016009212854067510346634629301758928512679) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-299887118683651788894363634016009212854067510346634629301758928512679 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136045724552342175118969435739034645672651989721870926602217168704889159357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH3)) = N3.frac (136045724552342175118969435739034645672651989721870926602217168704889159357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136045724552342175118969435739034645672651989721870926602217168704889159357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136045724552342175118969435739034645672651989721870926602217168704889159357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH3)) = q11EdgeS000G006082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F00AtanDown ^ 2) 2 3 q11EdgeS000G006082F00AtanH3 q11EdgeS000G006082F00AtanH2 q11EdgeS000G006082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e98c2e42517477e2 : q11EdgeS000G006082F00AtanH1 = N3.frac (822347395455195985863350253164161084540428699496375468355180828254864031396844009915288000230018281) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanH1_exact : hsum (-q11EdgeS000G006082F00AtanDown ^ 2) 1 5 = q11EdgeS000G006082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge8 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (-18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F00AtanH1 = N3.frac (822347395455195985863350253164161084540428699496375468355180828254864031396844009915288000230018281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e98c2e42517477e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F00AtanH2 = N3.frac (136045724552342175118969435739034645672651989721870926602217168704889159357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b59759ff132d6b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18653959614062678049 : Int) * (136045724552342175118969435739034645672651989721870926602217168704889159357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2537791451465286244367903705493193870847203645282691476730252230187676234200614517467746854493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH2) = N3.frac (-2537791451465286244367903705493193870847203645282691476730252230187676234200614517467746854493) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2537791451465286244367903705493193870847203645282691476730252230187676234200614517467746854493 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822347395455195985863350253164161084540428699496375468355180828254864031396844009915288000230018281 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH2)) = N3.frac (822347395455195985863350253164161084540428699496375468355180828254864031396844009915288000230018281) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822347395455195985863350253164161084540428699496375468355180828254864031396844009915288000230018281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822347395455195985863350253164161084540428699496375468355180828254864031396844009915288000230018281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH2)) = q11EdgeS000G006082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F00AtanDown ^ 2) 1 4 q11EdgeS000G006082F00AtanH2 q11EdgeS000G006082F00AtanH1 q11EdgeS000G006082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c7b019c2bfd59da5 : q11EdgeS000G006082F00AtanH0 = N3.frac (994161089718425290065463182149927382455950837045116334890384323628724380720579161540706705737238142299278926798630755811837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanH0_exact : hsum (-q11EdgeS000G006082F00AtanDown ^ 2) 0 6 = q11EdgeS000G006082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge8 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (-18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F00AtanH0 = N3.frac (994161089718425290065463182149927382455950837045116334890384323628724380720579161540706705737238142299278926798630755811837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7b019c2bfd59da5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F00AtanH1 = N3.frac (822347395455195985863350253164161084540428699496375468355180828254864031396844009915288000230018281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e98c2e42517477e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18653959614062678049 : Int) * (822347395455195985863350253164161084540428699496375468355180828254864031396844009915288000230018281 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-5113345034516952065699071232189160985893194134717549419528639424953755904698391706755275614922803543794410877029137923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH1) = N3.frac (-5113345034516952065699071232189160985893194134717549419528639424953755904698391706755275614922803543794410877029137923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-5113345034516952065699071232189160985893194134717549419528639424953755904698391706755275614922803543794410877029137923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994161089718425290065463182149927382455950837045116334890384323628724380720579161540706705737238142299278926798630755811837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH1)) = N3.frac (994161089718425290065463182149927382455950837045116334890384323628724380720579161540706705737238142299278926798630755811837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994161089718425290065463182149927382455950837045116334890384323628724380720579161540706705737238142299278926798630755811837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994161089718425290065463182149927382455950837045116334890384323628724380720579161540706705737238142299278926798630755811837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082F00AtanDown ^ 2)) * q11EdgeS000G006082F00AtanH1)) = q11EdgeS000G006082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F00AtanDown ^ 2) 0 5 q11EdgeS000G006082F00AtanH1 q11EdgeS000G006082F00AtanH0 q11EdgeS000G006082F00AtanH1_exact hBridge33
theorem q11EdgeS000G006082F00AtanP0_exact : (q11EdgeS000G006082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G006082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_517ba69e327f65b9 : q11EdgeS000G006082F00AtanP1 = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanP1_exact : (q11EdgeS000G006082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G006082F00AtanP1 = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_517ba69e327f65b9
  have hBridge2 : q11EdgeS000G006082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge10 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18653959614062678049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F00AtanP0 * (q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18653959614062678049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18653959614062678049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F00AtanP0 * (q11EdgeS000G006082F00AtanDown ^ 2)) = q11EdgeS000G006082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00AtanDown ^ 2) 0 q11EdgeS000G006082F00AtanP0 q11EdgeS000G006082F00AtanP1 q11EdgeS000G006082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f7fedeaaf836f1fe : q11EdgeS000G006082F00AtanP2 = N3.frac (347970209283081416585464554709826446401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanP2_exact : (q11EdgeS000G006082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G006082F00AtanP2 = N3.frac (347970209283081416585464554709826446401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7fedeaaf836f1fe
  have hBridge2 : q11EdgeS000G006082F00AtanP1 = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_517ba69e327f65b9
  have hBridge3 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge10 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18653959614062678049 : Int) * (18653959614062678049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (347970209283081416585464554709826446401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F00AtanP1 * (q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (347970209283081416585464554709826446401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (347970209283081416585464554709826446401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (347970209283081416585464554709826446401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F00AtanP1 * (q11EdgeS000G006082F00AtanDown ^ 2)) = q11EdgeS000G006082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00AtanDown ^ 2) 1 q11EdgeS000G006082F00AtanP1 q11EdgeS000G006082F00AtanP2 q11EdgeS000G006082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ec4e67c7bc95ab58 : q11EdgeS000G006082F00AtanP3 = N3.frac (6491022230863538732287150814885329180161255332003017751649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanP3_exact : (q11EdgeS000G006082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G006082F00AtanP3 = N3.frac (6491022230863538732287150814885329180161255332003017751649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec4e67c7bc95ab58
  have hBridge2 : q11EdgeS000G006082F00AtanP2 = N3.frac (347970209283081416585464554709826446401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7fedeaaf836f1fe
  have hBridge3 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge10 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (347970209283081416585464554709826446401 : Int) * (18653959614062678049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6491022230863538732287150814885329180161255332003017751649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F00AtanP2 * (q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (6491022230863538732287150814885329180161255332003017751649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6491022230863538732287150814885329180161255332003017751649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6491022230863538732287150814885329180161255332003017751649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F00AtanP2 * (q11EdgeS000G006082F00AtanDown ^ 2)) = q11EdgeS000G006082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00AtanDown ^ 2) 2 q11EdgeS000G006082F00AtanP2 q11EdgeS000G006082F00AtanP3 q11EdgeS000G006082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_110b2b7e7901142e : q11EdgeS000G006082F00AtanP4 = N3.frac (121083266548511480466655423344973812488669559562461731854986324318271725852801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanP4_exact : (q11EdgeS000G006082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G006082F00AtanP4 = N3.frac (121083266548511480466655423344973812488669559562461731854986324318271725852801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_110b2b7e7901142e
  have hBridge2 : q11EdgeS000G006082F00AtanP3 = N3.frac (6491022230863538732287150814885329180161255332003017751649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec4e67c7bc95ab58
  have hBridge3 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge10 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6491022230863538732287150814885329180161255332003017751649 : Int) * (18653959614062678049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (121083266548511480466655423344973812488669559562461731854986324318271725852801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F00AtanP3 * (q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (121083266548511480466655423344973812488669559562461731854986324318271725852801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121083266548511480466655423344973812488669559562461731854986324318271725852801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (121083266548511480466655423344973812488669559562461731854986324318271725852801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F00AtanP3 * (q11EdgeS000G006082F00AtanDown ^ 2)) = q11EdgeS000G006082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00AtanDown ^ 2) 3 q11EdgeS000G006082F00AtanP3 q11EdgeS000G006082F00AtanP4 q11EdgeS000G006082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c64b2825e44690dd : q11EdgeS000G006082F00AtanP5 = N3.frac (2258682364134719591354147804180965859541782809192210299042476593345178550066180089607130427865249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanP5_exact : (q11EdgeS000G006082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G006082F00AtanP5 = N3.frac (2258682364134719591354147804180965859541782809192210299042476593345178550066180089607130427865249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c64b2825e44690dd
  have hBridge2 : q11EdgeS000G006082F00AtanP4 = N3.frac (121083266548511480466655423344973812488669559562461731854986324318271725852801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_110b2b7e7901142e
  have hBridge3 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge10 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121083266548511480466655423344973812488669559562461731854986324318271725852801 : Int) * (18653959614062678049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2258682364134719591354147804180965859541782809192210299042476593345178550066180089607130427865249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F00AtanP4 * (q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (2258682364134719591354147804180965859541782809192210299042476593345178550066180089607130427865249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2258682364134719591354147804180965859541782809192210299042476593345178550066180089607130427865249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2258682364134719591354147804180965859541782809192210299042476593345178550066180089607130427865249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F00AtanP4 * (q11EdgeS000G006082F00AtanDown ^ 2)) = q11EdgeS000G006082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00AtanDown ^ 2) 4 q11EdgeS000G006082F00AtanP4 q11EdgeS000G006082F00AtanP5 q11EdgeS000G006082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5b0b6f61d4b6d3e0 : q11EdgeS000G006082F00AtanP6 = N3.frac (42133369601564671116229528507726672743828910051242645862195128250342950835552642593857109116728115191761015042219201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanP6_exact : (q11EdgeS000G006082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G006082F00AtanP6 = N3.frac (42133369601564671116229528507726672743828910051242645862195128250342950835552642593857109116728115191761015042219201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5b0b6f61d4b6d3e0
  have hBridge2 : q11EdgeS000G006082F00AtanP5 = N3.frac (2258682364134719591354147804180965859541782809192210299042476593345178550066180089607130427865249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c64b2825e44690dd
  have hBridge3 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4319022993 : Int) * (4319022993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18653959614062678049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F00AtanDown ^ 2) = (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanDown) := pow_two q11EdgeS000G006082F00AtanDown
  have hBridge10 : (q11EdgeS000G006082F00AtanDown ^ 2) = N3.frac (18653959614062678049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2258682364134719591354147804180965859541782809192210299042476593345178550066180089607130427865249 : Int) * (18653959614062678049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (42133369601564671116229528507726672743828910051242645862195128250342950835552642593857109116728115191761015042219201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F00AtanP5 * (q11EdgeS000G006082F00AtanDown ^ 2)) = N3.frac (42133369601564671116229528507726672743828910051242645862195128250342950835552642593857109116728115191761015042219201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42133369601564671116229528507726672743828910051242645862195128250342950835552642593857109116728115191761015042219201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (42133369601564671116229528507726672743828910051242645862195128250342950835552642593857109116728115191761015042219201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F00AtanP5 * (q11EdgeS000G006082F00AtanDown ^ 2)) = q11EdgeS000G006082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F00AtanDown ^ 2) 5 q11EdgeS000G006082F00AtanP5 q11EdgeS000G006082F00AtanP6 q11EdgeS000G006082F00AtanP5_exact hBridge19
def q11EdgeS000G006082F00AtanSeries : QI := ⟨((67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303 : Rat) / (5005 * 2 ^ 520)), ((67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G006082F00AtanShifted : QI := ⟨((67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303 : Rat) / (5005 * 2 ^ 520)), ((67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G006082F00AtanPositive : QI := ⟨((513410068185674310233672591652015824515159287874782652167672262314046980193105654421860204288046725303390290441029413733852290037495985126620036211587999080462670711793999923 : Rat) / (95462799072265625 * 2 ^ 520)), ((513410068185972321089923875714221888146936646109331980487853567504532991255407818172480889643301985408483442573957393480114581705524216805470652031725987267359849982137638861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G006082F00AtanValue : QI := ⟨((1722789825399 : Rat) / 1099511627776), ((1722789825401 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8586a694abc16db6 : q11EdgeS000G006082F00AtanSeries.lo = N3.frac (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9256f94a6097693 : q11EdgeS000G006082F00AtanSeries.hi = N3.frac (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanSeries_exact : atser q11EdgeS000G006082F00AtanRatio = q11EdgeS000G006082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082F00AtanRatio q11EdgeS000G006082F00AtanDown q11EdgeS000G006082F00AtanUp q11EdgeS000G006082F00AtanH0 q11EdgeS000G006082F00AtanP6 q11EdgeS000G006082F00AtanSeries
    q11EdgeS000G006082F00AtanDown_exact q11EdgeS000G006082F00AtanUp_exact q11EdgeS000G006082F00AtanH0_exact q11EdgeS000G006082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F00AtanDown = N3.frac (4319022993) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082F00AtanUp = N3.frac (2159511497) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G006082F00AtanH0 = N3.frac (994161089718425290065463182149927382455950837045116334890384323628724380720579161540706705737238142299278926798630755811837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7b019c2bfd59da5
  have hBridge7 : q11EdgeS000G006082F00AtanP6 = N3.frac (42133369601564671116229528507726672743828910051242645862195128250342950835552642593857109116728115191761015042219201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5b0b6f61d4b6d3e0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4319022993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4319022993 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4319022993 : Int) * (994161089718425290065463182149927382455950837045116334890384323628724380720579161540706705737238142299278926798630755811837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (4293804605239814723545429958900483538107556474875453628751458028359213795591867306970973567548416552907191572163650115268292384568141 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanH0) = N3.frac (4293804605239814723545429958900483538107556474875453628751458028359213795591867306970973567548416552907191572163650115268292384568141) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4319022993 : Int) * (42133369601564671116229528507726672743828910051242645862195128250342950835552642593857109116728115191761015042219201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (181974992081725063327478309090420477739983461369445795700977068365815064794220425224780014831658650442768428128363594865088593 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanP6) = N3.frac (181974992081725063327478309090420477739983461369445795700977068365815064794220425224780014831658650442768428128363594865088593) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (181974992081725063327478309090420477739983461369445795700977068365815064794220425224780014831658650442768428128363594865088593 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (181974992081725063327478309090420477739983461369445795700977068365815064794220425224780014831658650442768428128363594865088593 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanP6) / (13 : Rat)) = N3.frac (181974992081725063327478309090420477739983461369445795700977068365815064794220425224780014831658650442768428128363594865088593) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4293804605239814723545429958900483538107556474875453628751458028359213795591867306970973567548416552907191572163650115268292384568141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (181974992081725063327478309090420477739983461369445795700977068365815064794220425224780014831658650442768428128363594865088593 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanH0) - ((q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanP6) / (13 : Rat))) = N3.frac (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4293804605239814723545429958900483538107556474875453628751458028359213795591867306970973567548416552907191572163650115268292384568141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (181974992081725063327478309090420477739983461369445795700977068365815064794220425224780014831658650442768428128363594865088593 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (67481586271509959730201054490714570383654088623083354953883247393761609898085857767406783622328249114993518206951924245120760189987713068076657386657291112913 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanH0) + ((q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanP6) / (13 : Rat))) = N3.frac (67481586271509959730201054490714570383654088623083354953883247393761609898085857767406783622328249114993518206951924245120760189987713068076657386657291112913) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2159511497 : Int) * 1099511627776 - (4319022993 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G006082F00AtanUp - q11EdgeS000G006082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((67481586271509959730201054490714570383654088623083354953883247393761609898085857767406783622328249114993518206951924245120760189987713068076657386657291112913 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanH0) + ((q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G006082F00AtanUp - q11EdgeS000G006082F00AtanDown)) = N3.frac (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082F00AtanSeries.lo = N3.frac (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8586a694abc16db6
  have hBridge52 : q11EdgeS000G006082F00AtanSeries.hi = N3.frac (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9256f94a6097693
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanH0) - ((q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanP6) / (13 : Rat))) = q11EdgeS000G006082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanH0) + ((q11EdgeS000G006082F00AtanDown * q11EdgeS000G006082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G006082F00AtanUp - q11EdgeS000G006082F00AtanDown)) = q11EdgeS000G006082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_80d687f2b6840c81 : q11EdgeS000G006082F00AtanShifted.lo = N3.frac (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54dcfdb13b1f52d0 : q11EdgeS000G006082F00AtanShifted.hi = N3.frac (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanShifted_exact : atanS q11EdgeS000G006082F00AtanReduced = q11EdgeS000G006082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082F00AtanReduced q11EdgeS000G006082F00AtanRatio q11EdgeS000G006082F00AtanIndex q11EdgeS000G006082F00AtanSeries q11EdgeS000G006082F00AtanShifted
    q11EdgeS000G006082F00AtanIndex_exact q11EdgeS000G006082F00AtanRatio_exact q11EdgeS000G006082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F00AtanSeries.lo = N3.frac (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8586a694abc16db6
  have hBridge5 : q11EdgeS000G006082F00AtanSeries.hi = N3.frac (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9256f94a6097693
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082F00AtanSeries.lo) = N3.frac (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082F00AtanSeries.hi) = N3.frac (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082F00AtanShifted.lo = N3.frac (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80d687f2b6840c81
  have hBridge17 : q11EdgeS000G006082F00AtanShifted.hi = N3.frac (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54dcfdb13b1f52d0
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082F00AtanSeries.lo) = q11EdgeS000G006082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082F00AtanSeries.hi) = q11EdgeS000G006082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ccc65b6f37f0f82c : q11EdgeS000G006082F00AtanPositive.lo = N3.frac (513410068185674310233672591652015824515159287874782652167672262314046980193105654421860204288046725303390290441029413733852290037495985126620036211587999080462670711793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45e646ace70ebd4a : q11EdgeS000G006082F00AtanPositive.hi = N3.frac (513410068185972321089923875714221888146936646109331980487853567504532991255407818172480889643301985408483442573957393480114581705524216805470652031725987267359849982137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F00AtanPositive_exact : atanP q11EdgeS000G006082F00AtanMagnitude = q11EdgeS000G006082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082F00AtanMagnitude q11EdgeS000G006082F00AtanReduced q11EdgeS000G006082F00AtanShifted q11EdgeS000G006082F00AtanPositive
    q11EdgeS000G006082F00AtanReduced_exact q11EdgeS000G006082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F00AtanMagnitude = N3.frac (14532043471396503162309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (14532043471396503162309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14474959736846503162308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082F00AtanShifted.lo = N3.frac (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80d687f2b6840c81
  have hBridge24 : q11EdgeS000G006082F00AtanShifted.hi = N3.frac (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54dcfdb13b1f52d0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (67481586287134311224532595608779464518768885983355088657921428003811690481010843320199710551030381160826295522606858035383400337579430186351495254615273443793 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513410068185674310233672591652015824515159287874782652167672262314046980193105654421860204288046725303390290441029413733852290037495985126620036211587999080462670711793999923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082F00AtanShifted.hi) = N3.frac (513410068185674310233672591652015824515159287874782652167672262314046980193105654421860204288046725303390290441029413733852290037495985126620036211587999080462670711793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (67481586271509959730201054490574449639751160324321196655883623625901822632831384504717031279686571515101968479528843633700383029146781378417817418611172896303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (513410068185972321089923875714221888146936646109331980487853567504532991255407818172480889643301985408483442573957393480114581705524216805470652031725987267359849982137638861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082F00AtanShifted.lo) = N3.frac (513410068185972321089923875714221888146936646109331980487853567504532991255407818172480889643301985408483442573957393480114581705524216805470652031725987267359849982137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082F00AtanPositive.lo = N3.frac (513410068185674310233672591652015824515159287874782652167672262314046980193105654421860204288046725303390290441029413733852290037495985126620036211587999080462670711793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccc65b6f37f0f82c
  have hBridge46 : q11EdgeS000G006082F00AtanPositive.hi = N3.frac (513410068185972321089923875714221888146936646109331980487853567504532991255407818172480889643301985408483442573957393480114581705524216805470652031725987267359849982137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e646ace70ebd4a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (513410068185674310233672591652015824515159287874782652167672262314046980193105654421860204288046725303390290441029413733852290037495985126620036211587999080462670711793999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513410068185674310233672591652015824515159287874782652167672262314046980193105654421860204288046725303390290441029413733852290037495985126620036211587999080462670711793999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082F00AtanShifted.hi) = q11EdgeS000G006082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (513410068185972321089923875714221888146936646109331980487853567504532991255407818172480889643301985408483442573957393480114581705524216805470652031725987267359849982137638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (513410068185972321089923875714221888146936646109331980487853567504532991255407818172480889643301985408483442573957393480114581705524216805470652031725987267359849982137638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082F00AtanShifted.lo) = q11EdgeS000G006082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082F00AtanValue_exact : atanI q11EdgeS000G006082F00AtanArgument = q11EdgeS000G006082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082F00AtanArgument q11EdgeS000G006082F00AtanMagnitude q11EdgeS000G006082F00AtanPositive q11EdgeS000G006082F00AtanValue
    q11EdgeS000G006082F00AtanMagnitude_exact q11EdgeS000G006082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F00AtanArgument = N3.frac (14532043471396503162309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (14532043471396503162309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532043471396503162309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082F00AtanPositive.lo = N3.frac (513410068185674310233672591652015824515159287874782652167672262314046980193105654421860204288046725303390290441029413733852290037495985126620036211587999080462670711793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccc65b6f37f0f82c
  have hBridge10 : q11EdgeS000G006082F00AtanPositive.hi = N3.frac (513410068185972321089923875714221888146936646109331980487853567504532991255407818172480889643301985408483442573957393480114581705524216805470652031725987267359849982137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45e646ace70ebd4a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1722789825399 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (513410068185674310233672591652015824515159287874782652167672262314046980193105654421860204288046725303390290441029413733852290037495985126620036211587999080462670711793999923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21827480339147368313470870441470249233421425456444852037019268548104641617076203717416544328274476849720365879772197925675700000826495756353198749463771128901416527748661248 rfl
  have hInt13 : (513410068185674310233672591652015824515159287874782652167672262314046980193105654421860204288046725303390290441029413733852290037495985126620036211587999080462670711793999923 : Int) * 1099511627776 < ((1722789825399 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 305838919511256432874849418210972425903464443352465933390258197398318351403031719226398791913548529281083391201396565182346947379416632088284986862232766471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G006082F00AtanPositive.lo) = N3.frac (1722789825399) 1099511627776 := root129_rdn_cert (1722789825399 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1722789825401 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (513410068185972321089923875714221888146936646109331980487853567504532991255407818172480889643301985408483442573957393480114581705524216805470652031725987267359849982137638861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21827482140512451651505247101985006586945139737536648045253574270676664008819366067037082223696000505365948586615198579456282156473241051651645446943727807319828135344603135 rfl
  have hInt17 : (513410068185972321089923875714221888146936646109331980487853567504532991255407818172480889643301985408483442573957393480114581705524216805470652031725987267359849982137638861 : Int) * 1099511627776 ≤ (1722789825401 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 305838917709891349536815041550457668549940729071374137382023891675746329011288556876778254018127005625437808494553564528566365223769886792986540164752809792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G006082F00AtanPositive.hi) = N3.frac (1722789825401) 1099511627776 := root129_rup_cert (1722789825401 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082F00AtanValue.lo = N3.frac (1722789825399) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G006082F00AtanValue.hi = N3.frac (1722789825401) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722789825399 : Int) * 1099511627776 = (1722789825399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082F00AtanPositive.lo) = q11EdgeS000G006082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722789825401 : Int) * 1099511627776 = (1722789825401 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082F00AtanPositive.hi) = q11EdgeS000G006082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082F00 : EV := ⟨⟨((14590867341 : Rat) / 68719476736), ((58363469365 : Rat) / 274877906944)⟩, ⟨((2346140228439 : Rat) / 2199023255552), ((2346140228441 : Rat) / 2199023255552)⟩, ⟨((1722789825399 : Rat) / 1099511627776), ((1722789825401 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G006082F00AtU_exact : edge q11EdgeS000G006082F00U q11EdgeS000G006082Y = q11EdgeS000G006082F00 := by
  refine q11Edge082_exact q11EdgeS000G006082F00U q11EdgeS000G006082Y q11EdgeS000G006082F00LogArgument q11EdgeS000G006082F00AtanArgument q11EdgeS000G006082F00LogValue q11EdgeS000G006082F00AtanValue q11EdgeS000G006082F00
    q11EdgeS000G006082F00LogArgument_exact q11EdgeS000G006082F00AtanArgument_exact q11EdgeS000G006082F00LogValue_exact q11EdgeS000G006082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F00U = N3.frac (14532043471396503162309) (5000124275004297205000) := rfl
  have hBridge5 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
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
  have hInt17 : 0 < (5000124275004297205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000124275004297204999 rfl
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (14532043471396503162309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532043471396503162309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082F00LogValue.lo = N3.frac (2346140228439) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G006082F00LogValue.hi = N3.frac (2346140228441) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2346140228439 : Int) * (2199023255552 : Int) = (2346140228439 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.lo) = N3.frac (2346140228439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2346140228441 : Int) * (2199023255552 : Int) = (2346140228441 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.hi) = N3.frac (2346140228441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082F00AtanValue.lo = N3.frac (1722789825399) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G006082F00AtanValue.hi = N3.frac (1722789825401) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2346140228439 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147116972887 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.lo) - (1 : Rat)) = N3.frac (147116972887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532043471396503162309 : Int) * (147116972887 : Int) * (10995389561384533378528874332160000 : Int) = (2137910245374144715756022913316083 : Int) * 5000124275004297205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.lo) - (1 : Rat))) = N3.frac (2137910245374144715756022913316083) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (1722789825399 : Int) * (8590148094831666701975683072 : Int) = (153661370435183380992890625 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082F00AtanValue.lo) = N3.frac (153661370435183380992890625) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2137910245374144715756022913316083 : Int) * 8590148094831666701975683072 + (153661370435183380992890625 : Int) * 10995389561384533378528874332160000) * (10995389561384533378528874332160000 : Int) = (2334596799531179443426922913316083 : Int) * 10995389561384533378528874332160000 * 8590148094831666701975683072 := rfl
  have hBridge57 : ((q11EdgeS000G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F00AtanValue.lo)) = N3.frac (2334596799531179443426922913316083) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2346140228441 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147116972889 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.hi) - (1 : Rat)) = N3.frac (147116972889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532043471396503162309 : Int) * (147116972889 : Int) * (10995389561384533378528874332160000 : Int) = (2137910245403208802698815919640701 : Int) * 5000124275004297205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.hi) - (1 : Rat))) = N3.frac (2137910245403208802698815919640701) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (1722789825401 : Int) * (8590148094831666701975683072 : Int) = (153661370435361767663359375 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082F00AtanValue.hi) = N3.frac (153661370435361767663359375) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2137910245403208802698815919640701 : Int) * 8590148094831666701975683072 + (153661370435361767663359375 : Int) * 10995389561384533378528874332160000) * (10995389561384533378528874332160000 : Int) = (2334596799560471865307915919640701 : Int) * 10995389561384533378528874332160000 * 8590148094831666701975683072 := rfl
  have hBridge77 : ((q11EdgeS000G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F00AtanValue.hi)) = N3.frac (2334596799560471865307915919640701) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995389561384533378528874332160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (233453877456 : Int) * 10995389561384533378528874332160000 ≤ (2334596799531179443426922913316083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8720618462664226225334085545361408 rfl
  have hInt80 : (2334596799531179443426922913316083 : Int) * 1099511627776 < ((233453877456 : Int)+1) * 10995389561384533378528874332160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2274771098720307153194788786798591 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F00AtanValue.lo))) = N3.frac (233453877456) 1099511627776 := root129_rdn_cert (233453877456 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995389561384533378528874332160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((233453877460 : Int)-1) * 10995389561384533378528874332160000 < (2334596799560471865307915919640701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7941808242382566229000062790270975 rfl
  have hInt84 : (2334596799560471865307915919640701 : Int) * 1099511627776 ≤ (233453877460 : Int) * 10995389561384533378528874332160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3053581319001967149528811541889024 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F00AtanValue.hi))) = N3.frac (233453877460) 1099511627776 := root129_rup_cert (233453877460 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082F00.g.lo = N3.frac (14590867341) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (233453877456 : Int) * 68719476736 = (14590867341 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F00AtanValue.lo))) = q11EdgeS000G006082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082F00.g.hi = N3.frac (58363469365) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (233453877460 : Int) * 274877906944 = (58363469365 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F00AtanValue.hi))) = q11EdgeS000G006082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082F00.l.lo = N3.frac (2346140228439) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2346140228439 : Int) * 2199023255552 = (2346140228439 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.lo) = q11EdgeS000G006082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082F00.l.hi = N3.frac (2346140228441) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2346140228441 : Int) * 2199023255552 = (2346140228441 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F00LogValue.hi) = q11EdgeS000G006082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082F00.a.lo = N3.frac (1722789825399) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722789825399 : Int) * 1099511627776 = (1722789825399 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G006082F00AtanValue.lo = q11EdgeS000G006082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082F00.a.hi = N3.frac (1722789825401) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722789825401 : Int) * 1099511627776 = (1722789825401 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G006082F00AtanValue.hi = q11EdgeS000G006082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082F00_exact : edge (q11EdgeS000G006082X + frequencyEdge 0) q11EdgeS000G006082Y = q11EdgeS000G006082F00 := by
  rw [q11EdgeS000G006082F00U_exact]
  exact q11EdgeS000G006082F00AtU_exact

end Li2Lean.P0.Q11Data
end
