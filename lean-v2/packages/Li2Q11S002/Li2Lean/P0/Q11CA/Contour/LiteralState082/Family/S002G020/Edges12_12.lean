/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G020.Coordinates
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
def q11EdgeS002G020082F03U : Rat := ((7407978339161073905661 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082F03LogArgument : Rat := ((54927022450007585368161204757242888727846921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082F03AtanArgument : Rat := ((7407978339161073905661 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082F03U_exact : q11EdgeS002G020082X + frequencyEdge 3 = q11EdgeS002G020082F03U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 2 + (7 : Int) * 1257456665819175445000) * (1257456665819175445000 : Int) = (7407978339161073905661 : Int) * 1257456665819175445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G020082X + frequencyEdge 3) = N3.frac (7407978339161073905661) (1257456665819175445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082F03U = N3.frac (7407978339161073905661) (1257456665819175445000) := rfl
  have hInt9 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7407978339161073905661 : Int) * 1257456665819175445000 = (7407978339161073905661 : Int) * 1257456665819175445000 := rfl
  have hBridge12 : (q11EdgeS002G020082X + frequencyEdge 3) = q11EdgeS002G020082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082F03LogArgument_exact : q11EdgeS002G020082F03U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082F03LogArgument := by
  have hBridge1 : q11EdgeS002G020082F03U = N3.frac (7407978339161073905661) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7407978339161073905661 : Int) * (7407978339161073905661 : Int) * (1581197266413077471910230259690948025000000 : Int) = (54878143073479662929255579757242888727846921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082F03U * q11EdgeS002G020082F03U) = N3.frac (54878143073479662929255579757242888727846921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03U ^ 2) = (q11EdgeS002G020082F03U * q11EdgeS002G020082F03U) := pow_two q11EdgeS002G020082F03U
  have hBridge8 : (q11EdgeS002G020082F03U ^ 2) = N3.frac (54878143073479662929255579757242888727846921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((54878143073479662929255579757242888727846921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (54927022450007585368161204757242888727846921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082F03U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (54927022450007585368161204757242888727846921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082F03LogArgument = N3.frac (54927022450007585368161204757242888727846921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54927022450007585368161204757242888727846921 : Int) * 1581197266413077471910230259690948025000000 = (54927022450007585368161204757242888727846921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082F03U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082F03AtanArgument_exact : q11EdgeS002G020082F03U / q11EdgeS002G020082Y = q11EdgeS002G020082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G020082F03U = N3.frac (7407978339161073905661) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7407978339161073905661 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (7407978339161073905661 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082F03U / q11EdgeS002G020082Y) = N3.frac (7407978339161073905661) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082F03AtanArgument = N3.frac (7407978339161073905661) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7407978339161073905661 : Int) * 221086807675000000000 = (7407978339161073905661 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082F03U / q11EdgeS002G020082Y) = q11EdgeS002G020082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082F03LogK : Int := 5
def q11EdgeS002G020082F03LogDown : Rat := ((149196921915 : Rat) / 137438953472)
def q11EdgeS002G020082F03LogUp : Rat := ((1193575375321 : Rat) / 1099511627776)
def q11EdgeS002G020082F03LogY : Rat := ((11757968443 : Rat) / 286635875387)
theorem q11EdgeS002G020082F03LogK_exact : logRed q11EdgeS002G020082F03LogArgument = q11EdgeS002G020082F03LogK := by
  have hBridge1 : q11EdgeS002G020082F03LogArgument = N3.frac (54927022450007585368161204757242888727846921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (240941368420907112149085855454626324511481 : Int) * 54927022450007585368161204757242888727846921 + (-8369728580680057477837889052525197455334731 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082F03LogArgument.num = (54927022450007585368161204757242888727846921 : Int) ∧ q11EdgeS002G020082F03LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (240941368420907112149085855454626324511481) (-8369728580680057477837889052525197455334731) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54927022450007585368161204757242888727846921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54927022450007585368161204757242888727846921 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54927022450007585368161204757242888727846921 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50598312525218479101127368310110336800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54927022450007585368161204757242888727846921 : Int) * 1 * (50598312525218479101127368310110336800000000 : Int) = (54927022450007585368161204757242888727846921 : Int) * 1581197266413077471910230259690948025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082F03LogArgument / pow2z (5 : Int)) = N3.frac (54927022450007585368161204757242888727846921) (50598312525218479101127368310110336800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50598312525218479101127368310110336800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50598312525218479101127368310110336799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54927022450007585368161204757242888727846921 : Int) * 3 ≤ (4 : Int) * 50598312525218479101127368310110336800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37612182750851160300025858968712681016459237 rfl
  have hBridge42 : (q11EdgeS002G020082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50598312525218479101127368310110336800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50598312525218479101127368310110336799999999 rfl
  have hInt45 : (2 : Int) * 50598312525218479101127368310110336800000000 ≤ (54927022450007585368161204757242888727846921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63584442299585797902228877651507992583540763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G020082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G020082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54927022450007585368161204757242888727846921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G020082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G020082F03LogDown_exact : rdn (q11EdgeS002G020082F03LogArgument / pow2z q11EdgeS002G020082F03LogK) = q11EdgeS002G020082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G020082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F03LogArgument = N3.frac (54927022450007585368161204757242888727846921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50598312525218479101127368310110336800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54927022450007585368161204757242888727846921 : Int) * 1 * (50598312525218479101127368310110336800000000 : Int) = (54927022450007585368161204757242888727846921 : Int) * 1581197266413077471910230259690948025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F03LogArgument / pow2z q11EdgeS002G020082F03LogK) = N3.frac (54927022450007585368161204757242888727846921) (50598312525218479101127368310110336800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50598312525218479101127368310110336800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1193575375320 : Int) * 50598312525218479101127368310110336800000000 ≤ (54927022450007585368161204757242888727846921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50432613566531620745544114283802192459677696 rfl
  have hInt18 : (54927022450007585368161204757242888727846921 : Int) * 1099511627776 < ((1193575375320 : Int)+1) * 50598312525218479101127368310110336800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165698958686858355583254026308144340322303 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082F03LogArgument / pow2z q11EdgeS002G020082F03LogK)) = N3.frac (1193575375320) 1099511627776 := root129_rdn_cert (1193575375320 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082F03LogDown = N3.frac (149196921915) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193575375320 : Int) * 137438953472 = (149196921915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082F03LogArgument / pow2z q11EdgeS002G020082F03LogK)) = q11EdgeS002G020082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082F03LogUp_exact : rup (q11EdgeS002G020082F03LogArgument / pow2z q11EdgeS002G020082F03LogK) = q11EdgeS002G020082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G020082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F03LogArgument = N3.frac (54927022450007585368161204757242888727846921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50598312525218479101127368310110336800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54927022450007585368161204757242888727846921 : Int) * 1 * (50598312525218479101127368310110336800000000 : Int) = (54927022450007585368161204757242888727846921 : Int) * 1581197266413077471910230259690948025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F03LogArgument / pow2z q11EdgeS002G020082F03LogK) = N3.frac (54927022450007585368161204757242888727846921) (50598312525218479101127368310110336800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50598312525218479101127368310110336800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1193575375321 : Int)-1) * 50598312525218479101127368310110336800000000 < (54927022450007585368161204757242888727846921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50432613566531620745544114283802192459677695 rfl
  have hInt18 : (54927022450007585368161204757242888727846921 : Int) * 1099511627776 ≤ (1193575375321 : Int) * 50598312525218479101127368310110336800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165698958686858355583254026308144340322304 rfl
  have hBridge19 : (rup (q11EdgeS002G020082F03LogArgument / pow2z q11EdgeS002G020082F03LogK)) = N3.frac (1193575375321) 1099511627776 := root129_rup_cert (1193575375321 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082F03LogUp = N3.frac (1193575375321) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193575375321 : Int) * 1099511627776 = (1193575375321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082F03LogArgument / pow2z q11EdgeS002G020082F03LogK)) = q11EdgeS002G020082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082F03LogY_exact : logCoordinate q11EdgeS002G020082F03LogDown = q11EdgeS002G020082F03LogY := by
  have hBridge1 : q11EdgeS002G020082F03LogDown = N3.frac (149196921915) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((149196921915 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (11757968443 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082F03LogDown - (1 : Rat)) = N3.frac (11757968443) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((149196921915 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (286635875387 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082F03LogDown + (1 : Rat)) = N3.frac (286635875387) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11757968443 : Int) * 137438953472 * (286635875387 : Int) = (11757968443 : Int) * 137438953472 * (286635875387 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082F03LogDown - (1 : Rat)) / (q11EdgeS002G020082F03LogDown + (1 : Rat))) = N3.frac (11757968443) (286635875387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082F03LogDown = ((q11EdgeS002G020082F03LogDown - (1 : Rat)) / (q11EdgeS002G020082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082F03LogDown = N3.frac (11757968443) (286635875387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt23 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11757968443 : Int) * 286635875387 = (11757968443 : Int) * 286635875387 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082F03LogDown = q11EdgeS002G020082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082F03LogH0 : Rat := ((12979335810578650005057619618644078923965553808811251592548150960543926188999810443599216268131890209632957057648143372 : Rat) / 12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785)
def q11EdgeS002G020082F03LogH1 : Rat := ((52682348380935842337942154917760298542093651185000567425353574866238113030828195848790445196163 : Rat) / 157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265)
def q11EdgeS002G020082F03LogH2 : Rat := ((384803369697640936152775382666992756438599205671671843227766498087850592 : Rat) / 1921704087447336604206259199286235925942891737341825454435228452567055185)
def q11EdgeS002G020082F03LogH3 : Rat := ((669154146883696315438463770569618581149955187839 : Rat) / 4677948301734790685441012764089768801394498579173)
def q11EdgeS002G020082F03LogH4 : Rat := ((905005624044748970995700 : Rat) / 8133852380828307447577131)
def q11EdgeS002G020082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082F03LogP1 : Rat := ((138249821906583844249 : Rat) / 82160125058871792399769)
def q11EdgeS002G020082F03LogP2 : Rat := ((19113013257202150199726525511295090374001 : Rat) / 6750286149689452648544029962611498991911253361)
def q11EdgeS002G020082F03LogP3 : Rat := ((2642370678906373259823732715065256368910334605722701742970249 : Rat) / 554604354241655585629512034426042114269232824629675455825462756873609)
def q11EdgeS002G020082F03LogP4 : Rat := ((365307275769985146943597424447113005269490000114731165643009593607850050056748001 : Rat) / 45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321)
def q11EdgeS002G020082F03LogP5 : Rat := ((50503665816379758137293747031632102777998090984089201648943857421376442962178366744751504350026096249 : Rat) / 3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849)
def q11EdgeS002G020082F03LogP6 : Rat := ((6982122804744127934984526035719024264198603158049027516738249052383686824984272902155392800552828109625525849888899122001 : Rat) / 307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881)
theorem q11EdgeS002G020082F03LogH6_exact : hsum (q11EdgeS002G020082F03LogY ^ 2) 6 0 = q11EdgeS002G020082F03LogH6 := by
  have hBridge1 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt2 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge6 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge8 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082F03LogH5_exact : hsum (q11EdgeS002G020082F03LogY ^ 2) 5 1 = q11EdgeS002G020082F03LogH5 := by
  have hBridge1 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt2 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge6 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge8 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (138249821906583844249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 82160125058871792399769 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH6)) = q11EdgeS002G020082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 5 0 q11EdgeS002G020082F03LogH6 q11EdgeS002G020082F03LogH5 q11EdgeS002G020082F03LogH6_exact hBridge32
theorem q11EdgeS002G020082F03LogH4_exact : hsum (q11EdgeS002G020082F03LogY ^ 2) 4 2 = q11EdgeS002G020082F03LogH4 := by
  have hBridge1 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt2 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge6 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge8 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F03LogH4 = N3.frac (905005624044748970995700) (8133852380828307447577131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (903761375647589716397459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (138249821906583844249 : Int) * (1 : Int) * (903761375647589716397459 : Int) = (138249821906583844249 : Int) * 82160125058871792399769 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH5) = N3.frac (138249821906583844249) (903761375647589716397459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (903761375647589716397459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8133852380828307447577131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 903761375647589716397459 + (138249821906583844249 : Int) * 9) * (8133852380828307447577131 : Int) = (905005624044748970995700 : Int) * 9 * 903761375647589716397459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH5)) = N3.frac (905005624044748970995700) (8133852380828307447577131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8133852380828307447577131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8133852380828307447577131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (905005624044748970995700 : Int) * 8133852380828307447577131 = (905005624044748970995700 : Int) * 8133852380828307447577131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH5)) = q11EdgeS002G020082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 4 1 q11EdgeS002G020082F03LogH5 q11EdgeS002G020082F03LogH4 q11EdgeS002G020082F03LogH5_exact hBridge32
theorem q11EdgeS002G020082F03LogH3_exact : hsum (q11EdgeS002G020082F03LogY ^ 2) 3 3 = q11EdgeS002G020082F03LogH3 := by
  have hBridge1 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt2 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge6 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge8 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F03LogH3 = N3.frac (669154146883696315438463770569618581149955187839) (4677948301734790685441012764089768801394498579173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F03LogH4 = N3.frac (905005624044748970995700) (8133852380828307447577131) := rfl
  have hInt19 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8133852380828307447577131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (668278328819255812205858966298538400199214082739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (138249821906583844249 : Int) * (905005624044748970995700 : Int) * (668278328819255812205858966298538400199214082739 : Int) = (125116866348643318943543467297168707248729300 : Int) * 82160125058871792399769 * 8133852380828307447577131 := rfl
  have hBridge23 : ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH4) = N3.frac (125116866348643318943543467297168707248729300) (668278328819255812205858966298538400199214082739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (668278328819255812205858966298538400199214082739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4677948301734790685441012764089768801394498579173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 668278328819255812205858966298538400199214082739 + (125116866348643318943543467297168707248729300 : Int) * 7) * (4677948301734790685441012764089768801394498579173 : Int) = (669154146883696315438463770569618581149955187839 : Int) * 7 * 668278328819255812205858966298538400199214082739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH4)) = N3.frac (669154146883696315438463770569618581149955187839) (4677948301734790685441012764089768801394498579173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4677948301734790685441012764089768801394498579173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4677948301734790685441012764089768801394498579173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (669154146883696315438463770569618581149955187839 : Int) * 4677948301734790685441012764089768801394498579173 = (669154146883696315438463770569618581149955187839 : Int) * 4677948301734790685441012764089768801394498579173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH4)) = q11EdgeS002G020082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 3 2 q11EdgeS002G020082F03LogH4 q11EdgeS002G020082F03LogH3 q11EdgeS002G020082F03LogH4_exact hBridge32
theorem q11EdgeS002G020082F03LogH2_exact : hsum (q11EdgeS002G020082F03LogY ^ 2) 2 4 = q11EdgeS002G020082F03LogH2 := by
  have hBridge1 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt2 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge6 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge8 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F03LogH2 = N3.frac (384803369697640936152775382666992756438599205671671843227766498087850592) (1921704087447336604206259199286235925942891737341825454435228452567055185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F03LogH3 = N3.frac (669154146883696315438463770569618581149955187839) (4677948301734790685441012764089768801394498579173) := rfl
  have hInt19 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4677948301734790685441012764089768801394498579173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384340817489467320841251839857247185188578347468365090887045690513411037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (138249821906583844249 : Int) * (669154146883696315438463770569618581149955187839 : Int) * (384340817489467320841251839857247185188578347468365090887045690513411037 : Int) = (92510441634723062304708561949114250004171640661350468144161514887911 : Int) * 82160125058871792399769 * 4677948301734790685441012764089768801394498579173 := rfl
  have hBridge23 : ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH3) = N3.frac (92510441634723062304708561949114250004171640661350468144161514887911) (384340817489467320841251839857247185188578347468365090887045690513411037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384340817489467320841251839857247185188578347468365090887045690513411037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1921704087447336604206259199286235925942891737341825454435228452567055185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 384340817489467320841251839857247185188578347468365090887045690513411037 + (92510441634723062304708561949114250004171640661350468144161514887911 : Int) * 5) * (1921704087447336604206259199286235925942891737341825454435228452567055185 : Int) = (384803369697640936152775382666992756438599205671671843227766498087850592 : Int) * 5 * 384340817489467320841251839857247185188578347468365090887045690513411037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH3)) = N3.frac (384803369697640936152775382666992756438599205671671843227766498087850592) (1921704087447336604206259199286235925942891737341825454435228452567055185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1921704087447336604206259199286235925942891737341825454435228452567055185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1921704087447336604206259199286235925942891737341825454435228452567055185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (384803369697640936152775382666992756438599205671671843227766498087850592 : Int) * 1921704087447336604206259199286235925942891737341825454435228452567055185 = (384803369697640936152775382666992756438599205671671843227766498087850592 : Int) * 1921704087447336604206259199286235925942891737341825454435228452567055185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH3)) = q11EdgeS002G020082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 2 3 q11EdgeS002G020082F03LogH3 q11EdgeS002G020082F03LogH2 q11EdgeS002G020082F03LogH3_exact hBridge32
theorem q11EdgeS002G020082F03LogH1_exact : hsum (q11EdgeS002G020082F03LogY ^ 2) 1 5 = q11EdgeS002G020082F03LogH1 := by
  have hBridge1 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt2 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge6 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge8 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F03LogH1 = N3.frac (52682348380935842337942154917760298542093651185000567425353574866238113030828195848790445196163) (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F03LogH2 = N3.frac (384803369697640936152775382666992756438599205671671843227766498087850592) (1921704087447336604206259199286235925942891737341825454435228452567055185) := rfl
  have hInt19 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1921704087447336604206259199286235925942891737341825454435228452567055185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (138249821906583844249 : Int) * (384803369697640936152775382666992756438599205671671843227766498087850592 : Int) * (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 : Int) = (53198997329752201725850101990772521974787273011193031303360844342682394953360129416910445408 : Int) * 82160125058871792399769 * 1921704087447336604206259199286235925942891737341825454435228452567055185 := rfl
  have hBridge23 : ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH2) = N3.frac (53198997329752201725850101990772521974787273011193031303360844342682394953360129416910445408) (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 + (53198997329752201725850101990772521974787273011193031303360844342682394953360129416910445408 : Int) * 3) * (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 : Int) = (52682348380935842337942154917760298542093651185000567425353574866238113030828195848790445196163 : Int) * 3 * 157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH2)) = N3.frac (52682348380935842337942154917760298542093651185000567425353574866238113030828195848790445196163) (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52682348380935842337942154917760298542093651185000567425353574866238113030828195848790445196163 : Int) * 157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 = (52682348380935842337942154917760298542093651185000567425353574866238113030828195848790445196163 : Int) * 157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH2)) = q11EdgeS002G020082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 1 4 q11EdgeS002G020082F03LogH2 q11EdgeS002G020082F03LogH1 q11EdgeS002G020082F03LogH2_exact hBridge32
theorem q11EdgeS002G020082F03LogH0_exact : hsum (q11EdgeS002G020082F03LogY ^ 2) 0 6 = q11EdgeS002G020082F03LogH0 := by
  have hBridge1 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt2 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge6 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge8 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F03LogH0 = N3.frac (12979335810578650005057619618644078923965553808811251592548150960543926188999810443599216268131890209632957057648143372) (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F03LogH1 = N3.frac (52682348380935842337942154917760298542093651185000567425353574866238113030828195848790445196163) (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265) := rfl
  have hInt19 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (138249821906583844249 : Int) * (52682348380935842337942154917760298542093651185000567425353574866238113030828195848790445196163 : Int) * (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 : Int) = (7283325281284985934958621436697201591485240138963938767727851290690886320178740030336228555737349959580607444416587 : Int) * 82160125058871792399769 * 157887448150818270408648914447308578060356591735968123182150642065686291907624507158120604252265 := rfl
  have hBridge23 : ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH1) = N3.frac (7283325281284985934958621436697201591485240138963938767727851290690886320178740030336228555737349959580607444416587) (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 + (7283325281284985934958621436697201591485240138963938767727851290690886320178740030336228555737349959580607444416587 : Int) * 1) * (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 : Int) = (12979335810578650005057619618644078923965553808811251592548150960543926188999810443599216268131890209632957057648143372 : Int) * 1 * 12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH1)) = N3.frac (12979335810578650005057619618644078923965553808811251592548150960543926188999810443599216268131890209632957057648143372) (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12979335810578650005057619618644078923965553808811251592548150960543926188999810443599216268131890209632957057648143372 : Int) * 12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 = (12979335810578650005057619618644078923965553808811251592548150960543926188999810443599216268131890209632957057648143372 : Int) * 12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082F03LogY ^ 2) * q11EdgeS002G020082F03LogH1)) = q11EdgeS002G020082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 0 5 q11EdgeS002G020082F03LogH1 q11EdgeS002G020082F03LogH0 q11EdgeS002G020082F03LogH1_exact hBridge32
theorem q11EdgeS002G020082F03LogP0_exact : (q11EdgeS002G020082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082F03LogP0 := by
  have hBridge1 : q11EdgeS002G020082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082F03LogP1_exact : (q11EdgeS002G020082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082F03LogP1 := by
  have hBridge1 : q11EdgeS002G020082F03LogP1 = N3.frac (138249821906583844249) (82160125058871792399769) := rfl
  have hBridge2 : q11EdgeS002G020082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt4 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge8 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge10 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (138249821906583844249 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 1 * 82160125058871792399769 := rfl
  have hBridge15 : (q11EdgeS002G020082F03LogP0 * (q11EdgeS002G020082F03LogY ^ 2)) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138249821906583844249 : Int) * 82160125058871792399769 = (138249821906583844249 : Int) * 82160125058871792399769 := rfl
  have hBridge19 : (q11EdgeS002G020082F03LogP0 * (q11EdgeS002G020082F03LogY ^ 2)) = q11EdgeS002G020082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 0 q11EdgeS002G020082F03LogP0 q11EdgeS002G020082F03LogP1 q11EdgeS002G020082F03LogP0_exact hBridge19
theorem q11EdgeS002G020082F03LogP2_exact : (q11EdgeS002G020082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082F03LogP2 := by
  have hBridge1 : q11EdgeS002G020082F03LogP2 = N3.frac (19113013257202150199726525511295090374001) (6750286149689452648544029962611498991911253361) := rfl
  have hBridge2 : q11EdgeS002G020082F03LogP1 = N3.frac (138249821906583844249) (82160125058871792399769) := rfl
  have hBridge3 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt4 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge8 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge10 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge9.trans hBridge8
  have hInt11 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6750286149689452648544029962611498991911253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138249821906583844249 : Int) * (138249821906583844249 : Int) * (6750286149689452648544029962611498991911253361 : Int) = (19113013257202150199726525511295090374001 : Int) * 82160125058871792399769 * 82160125058871792399769 := rfl
  have hBridge15 : (q11EdgeS002G020082F03LogP1 * (q11EdgeS002G020082F03LogY ^ 2)) = N3.frac (19113013257202150199726525511295090374001) (6750286149689452648544029962611498991911253361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6750286149689452648544029962611498991911253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6750286149689452648544029962611498991911253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19113013257202150199726525511295090374001 : Int) * 6750286149689452648544029962611498991911253361 = (19113013257202150199726525511295090374001 : Int) * 6750286149689452648544029962611498991911253361 := rfl
  have hBridge19 : (q11EdgeS002G020082F03LogP1 * (q11EdgeS002G020082F03LogY ^ 2)) = q11EdgeS002G020082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 1 q11EdgeS002G020082F03LogP1 q11EdgeS002G020082F03LogP2 q11EdgeS002G020082F03LogP1_exact hBridge19
theorem q11EdgeS002G020082F03LogP3_exact : (q11EdgeS002G020082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082F03LogP3 := by
  have hBridge1 : q11EdgeS002G020082F03LogP3 = N3.frac (2642370678906373259823732715065256368910334605722701742970249) (554604354241655585629512034426042114269232824629675455825462756873609) := rfl
  have hBridge2 : q11EdgeS002G020082F03LogP2 = N3.frac (19113013257202150199726525511295090374001) (6750286149689452648544029962611498991911253361) := rfl
  have hBridge3 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt4 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge8 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge10 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge9.trans hBridge8
  have hInt11 : (6750286149689452648544029962611498991911253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (554604354241655585629512034426042114269232824629675455825462756873609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19113013257202150199726525511295090374001 : Int) * (138249821906583844249 : Int) * (554604354241655585629512034426042114269232824629675455825462756873609 : Int) = (2642370678906373259823732715065256368910334605722701742970249 : Int) * 6750286149689452648544029962611498991911253361 * 82160125058871792399769 := rfl
  have hBridge15 : (q11EdgeS002G020082F03LogP2 * (q11EdgeS002G020082F03LogY ^ 2)) = N3.frac (2642370678906373259823732715065256368910334605722701742970249) (554604354241655585629512034426042114269232824629675455825462756873609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (554604354241655585629512034426042114269232824629675455825462756873609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (554604354241655585629512034426042114269232824629675455825462756873609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2642370678906373259823732715065256368910334605722701742970249 : Int) * 554604354241655585629512034426042114269232824629675455825462756873609 = (2642370678906373259823732715065256368910334605722701742970249 : Int) * 554604354241655585629512034426042114269232824629675455825462756873609 := rfl
  have hBridge19 : (q11EdgeS002G020082F03LogP2 * (q11EdgeS002G020082F03LogY ^ 2)) = q11EdgeS002G020082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 2 q11EdgeS002G020082F03LogP2 q11EdgeS002G020082F03LogP3 q11EdgeS002G020082F03LogP2_exact hBridge19
theorem q11EdgeS002G020082F03LogP4_exact : (q11EdgeS002G020082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082F03LogP4 := by
  have hBridge1 : q11EdgeS002G020082F03LogP4 = N3.frac (365307275769985146943597424447113005269490000114731165643009593607850050056748001) (45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321) := rfl
  have hBridge2 : q11EdgeS002G020082F03LogP3 = N3.frac (2642370678906373259823732715065256368910334605722701742970249) (554604354241655585629512034426042114269232824629675455825462756873609) := rfl
  have hBridge3 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt4 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge8 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge10 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge9.trans hBridge8
  have hInt11 : (554604354241655585629512034426042114269232824629675455825462756873609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2642370678906373259823732715065256368910334605722701742970249 : Int) * (138249821906583844249 : Int) * (45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321 : Int) = (365307275769985146943597424447113005269490000114731165643009593607850050056748001 : Int) * 554604354241655585629512034426042114269232824629675455825462756873609 * 82160125058871792399769 := rfl
  have hBridge15 : (q11EdgeS002G020082F03LogP3 * (q11EdgeS002G020082F03LogY ^ 2)) = N3.frac (365307275769985146943597424447113005269490000114731165643009593607850050056748001) (45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (365307275769985146943597424447113005269490000114731165643009593607850050056748001 : Int) * 45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321 = (365307275769985146943597424447113005269490000114731165643009593607850050056748001 : Int) * 45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321 := rfl
  have hBridge19 : (q11EdgeS002G020082F03LogP3 * (q11EdgeS002G020082F03LogY ^ 2)) = q11EdgeS002G020082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 3 q11EdgeS002G020082F03LogP3 q11EdgeS002G020082F03LogP4 q11EdgeS002G020082F03LogP3_exact hBridge19
theorem q11EdgeS002G020082F03LogP5_exact : (q11EdgeS002G020082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082F03LogP5 := by
  have hBridge1 : q11EdgeS002G020082F03LogP5 = N3.frac (50503665816379758137293747031632102777998090984089201648943857421376442962178366744751504350026096249) (3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849) := rfl
  have hBridge2 : q11EdgeS002G020082F03LogP4 = N3.frac (365307275769985146943597424447113005269490000114731165643009593607850050056748001) (45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321) := rfl
  have hBridge3 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt4 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge8 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge10 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge9.trans hBridge8
  have hInt11 : (45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (365307275769985146943597424447113005269490000114731165643009593607850050056748001 : Int) * (138249821906583844249 : Int) * (3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849 : Int) = (50503665816379758137293747031632102777998090984089201648943857421376442962178366744751504350026096249 : Int) * 45566363102689255529191605901099156727375639750640150990519665819822883667424100189933796321 * 82160125058871792399769 := rfl
  have hBridge15 : (q11EdgeS002G020082F03LogP4 * (q11EdgeS002G020082F03LogY ^ 2)) = N3.frac (50503665816379758137293747031632102777998090984089201648943857421376442962178366744751504350026096249) (3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50503665816379758137293747031632102777998090984089201648943857421376442962178366744751504350026096249 : Int) * 3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849 = (50503665816379758137293747031632102777998090984089201648943857421376442962178366744751504350026096249 : Int) * 3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849 := rfl
  have hBridge19 : (q11EdgeS002G020082F03LogP4 * (q11EdgeS002G020082F03LogY ^ 2)) = q11EdgeS002G020082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 4 q11EdgeS002G020082F03LogP4 q11EdgeS002G020082F03LogP5 q11EdgeS002G020082F03LogP4_exact hBridge19
theorem q11EdgeS002G020082F03LogP6_exact : (q11EdgeS002G020082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082F03LogP6 := by
  have hBridge1 : q11EdgeS002G020082F03LogP6 = N3.frac (6982122804744127934984526035719024264198603158049027516738249052383686824984272902155392800552828109625525849888899122001) (307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881) := rfl
  have hBridge2 : q11EdgeS002G020082F03LogP5 = N3.frac (50503665816379758137293747031632102777998090984089201648943857421376442962178366744751504350026096249) (3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849) := rfl
  have hBridge3 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hInt4 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge8 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge10 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge9.trans hBridge8
  have hInt11 : (3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50503665816379758137293747031632102777998090984089201648943857421376442962178366744751504350026096249 : Int) * (138249821906583844249 : Int) * (307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881 : Int) = (6982122804744127934984526035719024264198603158049027516738249052383686824984272902155392800552828109625525849888899122001 : Int) * 3743738090994910539429339393133443498520654709573531790412820522151005859359201068851047630469308184609921053449849 * 82160125058871792399769 := rfl
  have hBridge15 : (q11EdgeS002G020082F03LogP5 * (q11EdgeS002G020082F03LogY ^ 2)) = N3.frac (6982122804744127934984526035719024264198603158049027516738249052383686824984272902155392800552828109625525849888899122001) (307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6982122804744127934984526035719024264198603158049027516738249052383686824984272902155392800552828109625525849888899122001 : Int) * 307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881 = (6982122804744127934984526035719024264198603158049027516738249052383686824984272902155392800552828109625525849888899122001 : Int) * 307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881 := rfl
  have hBridge19 : (q11EdgeS002G020082F03LogP5 * (q11EdgeS002G020082F03LogY ^ 2)) = q11EdgeS002G020082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03LogY ^ 2) 5 q11EdgeS002G020082F03LogP5 q11EdgeS002G020082F03LogP6 q11EdgeS002G020082F03LogP5_exact hBridge19
def q11EdgeS002G020082F03LogPositive : QI := ⟨((3900872769321 : Rat) / 1099511627776), ((3900872769323 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082F03LogPositive_exact : logPos q11EdgeS002G020082F03LogArgument q11EdgeS002G020082F03LogK = q11EdgeS002G020082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082F03LogArgument q11EdgeS002G020082F03LogK q11EdgeS002G020082F03LogDown q11EdgeS002G020082F03LogUp q11EdgeS002G020082F03LogY q11EdgeS002G020082F03LogH0 q11EdgeS002G020082F03LogP6 q11EdgeS002G020082F03LogPositive
    q11EdgeS002G020082F03LogDown_exact q11EdgeS002G020082F03LogUp_exact q11EdgeS002G020082F03LogY_exact q11EdgeS002G020082F03LogH0_exact q11EdgeS002G020082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F03LogDown = N3.frac (149196921915) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G020082F03LogUp = N3.frac (1193575375321) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082F03LogY = N3.frac (11757968443) (286635875387) := rfl
  have hBridge7 : q11EdgeS002G020082F03LogH0 = N3.frac (12979335810578650005057619618644078923965553808811251592548150960543926188999810443599216268131890209632957057648143372) (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785) := rfl
  have hBridge8 : q11EdgeS002G020082F03LogP6 = N3.frac (6982122804744127934984526035719024264198603158049027516738249052383686824984272902155392800552828109625525849888899122001) (307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (149196921915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149196921914 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (286635875387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286635875386 rfl
  have hInt15 : (0 : Int) * 286635875387 ≤ (11757968443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11757968443 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G020082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11757968443 : Int) * (12979335810578650005057619618644078923965553808811251592548150960543926188999810443599216268131890209632957057648143372 : Int) * (3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795 : Int) = (152610620871883592329009281872714774436788378103021151568514652952075622245581024928821416220226991646804963696601001565515609796 : Int) * 286635875387 * 12972052485297365019122660997207381722374068568672287653780423109253235302679631703568880039576152859673376450203726785 := rfl
  have hBridge21 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogH0) = N3.frac (152610620871883592329009281872714774436788378103021151568514652952075622245581024928821416220226991646804963696601001565515609796) (3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (152610620871883592329009281872714774436788378103021151568514652952075622245581024928821416220226991646804963696601001565515609796 : Int) * (3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795 : Int) = (305221241743767184658018563745429548873576756206042303137029305904151244491162049857642832440453983293609927393202003131031219592 : Int) * 1 * 3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogH0)) = N3.frac (305221241743767184658018563745429548873576756206042303137029305904151244491162049857642832440453983293609927393202003131031219592) (3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (88165179426992004918608648989911239975496033614748841017239990431090166077091197812128367358861745269941848246771630474178030378325208270976970923947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11757968443 : Int) * (6982122804744127934984526035719024264198603158049027516738249052383686824984272902155392800552828109625525849888899122001 : Int) * (88165179426992004918608648989911239975496033614748841017239990431090166077091197812128367358861745269941848246771630474178030378325208270976970923947 : Int) = (82095579603332106949102812821296178113198470617020606988646986649002043616159944754843135231169545867380277490274430932498165014443 : Int) * 286635875387 * 307585989743803795975491832442104118405980199762623934317728120564564304515632636579697279702057176287670624004909012119568922376000684881 := rfl
  have hBridge31 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) = N3.frac (82095579603332106949102812821296178113198470617020606988646986649002043616159944754843135231169545867380277490274430932498165014443) (88165179426992004918608648989911239975496033614748841017239990431090166077091197812128367358861745269941848246771630474178030378325208270976970923947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (286635875387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (11757968443 : Int) * (11757968443 : Int) * (82160125058871792399769 : Int) = (138249821906583844249 : Int) * 286635875387 * 286635875387 := rfl
  have hBridge36 : (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) = N3.frac (138249821906583844249) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G020082F03LogY ^ 2) = (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogY) := pow_two q11EdgeS002G020082F03LogY
  have hBridge38 : (q11EdgeS002G020082F03LogY ^ 2) = N3.frac (138249821906583844249) (82160125058871792399769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 82160125058871792399769 - (138249821906583844249 : Int) * 1) * (82160125058871792399769 : Int) = (82021875236965208555520 : Int) * 1 * 82160125058871792399769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2)) = N3.frac (82021875236965208555520) (82160125058871792399769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (88165179426992004918608648989911239975496033614748841017239990431090166077091197812128367358861745269941848246771630474178030378325208270976970923947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (82160125058871792399769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (88016824974690359052992328464045358378620703493050770767365074924668689806576919561321761857448115494522285090482347586700167291171390906208889077760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (82021875236965208555520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (82095579603332106949102812821296178113198470617020606988646986649002043616159944754843135231169545867380277490274430932498165014443 : Int) * 82160125058871792399769 * (88016824974690359052992328464045358378620703493050770767365074924668689806576919561321761857448115494522285090482347586700167291171390906208889077760 : Int) = (82095579603332106949102812821296178113198470617020606988646986649002043616159944754843135231169545867380277490274430932498165014443 : Int) * 88165179426992004918608648989911239975496033614748841017239990431090166077091197812128367358861745269941848246771630474178030378325208270976970923947 * (82021875236965208555520 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) / ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2))) = N3.frac (82095579603332106949102812821296178113198470617020606988646986649002043616159944754843135231169545867380277490274430932498165014443) (88016824974690359052992328464045358378620703493050770767365074924668689806576919561321761857448115494522285090482347586700167291171390906208889077760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (88016824974690359052992328464045358378620703493050770767365074924668689806576919561321761857448115494522285090482347586700167291171390906208889077760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (44008412487345179526496164232022679189310351746525385383682537462334344903288459780660880928724057747261142545241173793350083645585695453104444538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (82095579603332106949102812821296178113198470617020606988646986649002043616159944754843135231169545867380277490274430932498165014443 : Int) * (44008412487345179526496164232022679189310351746525385383682537462334344903288459780660880928724057747261142545241173793350083645585695453104444538880 : Int) = (82095579603332106949102812821296178113198470617020606988646986649002043616159944754843135231169545867380277490274430932498165014443 : Int) * 1 * 88016824974690359052992328464045358378620703493050770767365074924668689806576919561321761857448115494522285090482347586700167291171390906208889077760 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) / ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2)))) = N3.frac (82095579603332106949102812821296178113198470617020606988646986649002043616159944754843135231169545867380277490274430932498165014443) (44008412487345179526496164232022679189310351746525385383682537462334344903288459780660880928724057747261142545241173793350083645585695453104444538880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G020082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G020082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G020082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G020082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1193575375321 : Int) * 137438953472 - (149196921915 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G020082F03LogUp - q11EdgeS002G020082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1193575375320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (149196921915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1193575375320 : Int) = (1 : Int) * 1099511627776 * (149196921915 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G020082F03LogUp - q11EdgeS002G020082F03LogDown) / q11EdgeS002G020082F03LogDown) = N3.frac (1) (1193575375320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (44008412487345179526496164232022679189310351746525385383682537462334344903288459780660880928724057747261142545241173793350083645585695453104444538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((305221241743767184658018563745429548873576756206042303137029305904151244491162049857642832440453983293609927393202003131031219592 : Int) * 44008412487345179526496164232022679189310351746525385383682537462334344903288459780660880928724057747261142545241173793350083645585695453104444538880 - (82095579603332106949102812821296178113198470617020606988646986649002043616159944754843135231169545867380277490274430932498165014443 : Int) * 3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795) * (2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256 : Int) = (166898790733192457903907517077833182458345701859261776244877260343333807598535083405095697220276603505178044362127573363192837535358730815000897957719 : Int) * 3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795 * 44008412487345179526496164232022679189310351746525385383682537462334344903288459780660880928724057747261142545241173793350083645585695453104444538880 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) / ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2))))) = N3.frac (166898790733192457903907517077833182458345701859261776244877260343333807598535083405095697220276603505178044362127573363192837535358730815000897957719) (2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G020082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((166898790733192457903907517077833182458345701859261776244877260343333807598535083405095697220276603505178044362127573363192837535358730815000897957719 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256) * (193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000 : Int) = (687922832123743733798573770972612714581235456938926774370365780115664136236433491169971966840472416741134029752295387516063705594863682180017485039120197432078256551 : Int) * 2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) / ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2))))) + ((q11EdgeS002G020082F03LogK : Rat) * L2.lo)) = N3.frac (687922832123743733798573770972612714581235456938926774370365780115664136236433491169971966840472416741134029752295387516063705594863682180017485039120197432078256551) (193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (44008412487345179526496164232022679189310351746525385383682537462334344903288459780660880928724057747261142545241173793350083645585695453104444538880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10165943284576736470620613937597238892730691253447364023630666153799233672659634209332663494535257339617323927950711146263869322130295649667126688481280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((305221241743767184658018563745429548873576756206042303137029305904151244491162049857642832440453983293609927393202003131031219592 : Int) * 44008412487345179526496164232022679189310351746525385383682537462334344903288459780660880928724057747261142545241173793350083645585695453104444538880 + (82095579603332106949102812821296178113198470617020606988646986649002043616159944754843135231169545867380277490274430932498165014443 : Int) * 3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795) * (10165943284576736470620613937597238892730691253447364023630666153799233672659634209332663494535257339617323927950711146263869322130295649667126688481280 : Int) = (834493953665962327447695362128599322777228032735143169522079726780189466747583248864422636767277494263418698610968057545652388183580744889156726461261 : Int) * 3718255619689319169260695929663380222370954948050143295969223957804045440845468140167224022195101779382201629702135841508254140795 * 44008412487345179526496164232022679189310351746525385383682537462334344903288459780660880928724057747261142545241173793350083645585695453104444538880 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) / ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2))))) = N3.frac (834493953665962327447695362128599322777228032735143169522079726780189466747583248864422636767277494263418698610968057545652388183580744889156726461261) (10165943284576736470620613937597238892730691253447364023630666153799233672659634209332663494535257339617323927950711146263869322130295649667126688481280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (10165943284576736470620613937597238892730691253447364023630666153799233672659634209332663494535257339617323927950711146263869322130295649667126688481280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1193575375320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((834493953665962327447695362128599322777228032735143169522079726780189466747583248864422636767277494263418698610968057545652388183580744889156726461261 : Int) * 1193575375320 + (1 : Int) * 10165943284576736470620613937597238892730691253447364023630666153799233672659634209332663494535257339617323927950711146263869322130295649667126688481280) * (2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256 : Int) = (166898790734895909359910681973717792823830090210377589539846851427963383005118576081676974100317170441636650684736327571428992373849737335033596432553 : Int) * 10165943284576736470620613937597238892730691253447364023630666153799233672659634209332663494535257339617323927950711146263869322130295649667126688481280 * 1193575375320 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) / ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2))))) + ((q11EdgeS002G020082F03LogUp - q11EdgeS002G020082F03LogDown) / q11EdgeS002G020082F03LogDown)) = N3.frac (166898790734895909359910681973717792823830090210377589539846851427963383005118576081676974100317170441636650684736327571428992373849737335033596432553) (2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G020082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((166898790734895909359910681973717792823830090210377589539846851427963383005118576081676974100317170441636650684736327571428992373849737335033596432553 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256) * (193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000 : Int) = (687922832123906187589826775826858982551902819370330225544882484897966700803066158599932266385064339610414965976006783881024707827075912639831229374005250651841738329 : Int) * 2033188656915347294124122787519447778546138250689472804726133230759846734531926841866532698907051467923464785590142229252773864426059129933425337696256 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) / ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2))))) + ((q11EdgeS002G020082F03LogUp - q11EdgeS002G020082F03LogDown) / q11EdgeS002G020082F03LogDown)) + ((q11EdgeS002G020082F03LogK : Rat) * L2.hi)) = N3.frac (687922832123906187589826775826858982551902819370330225544882484897966700803066158599932266385064339610414965976006783881024707827075912639831229374005250651841738329) (193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3900872769321 : Int) * 193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000 ≤ (687922832123743733798573770972612714581235456938926774370365780115664136236433491169971966840472416741134029752295387516063705594863682180017485039120197432078256551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160688789016505063273094680762989941798691273652895610579262107213872442416171459007991691863591016885705073169548494958528380748174589643745019862859059006145560576 rfl
  have hInt114 : (687922832123743733798573770972612714581235456938926774370365780115664136236433491169971966840472416741134029752295387516063705594863682180017485039120197432078256551 : Int) * 1099511627776 < ((3900872769321 : Int)+1) * 193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33211191234363475976718664909564816134557079417313206399777393095103419565404205690278409579418499632264514689618816638606577941139215930045085737140940993854439423 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) / ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2))))) + ((q11EdgeS002G020082F03LogK : Rat) * L2.lo))) = N3.frac (3900872769321) 1099511627776 := root129_rdn_cert (3900872769321 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3900872769323 : Int)-1) * 193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000 < (687922832123906187589826775826858982551902819370330225544882484897966700803066158599932266385064339610414965976006783881024707827075912639831229374005250651841738329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145408641224610401966825057091999071854400661659687918893359090902520761407103217640538202085504154345895390590582118461432476424319771496918241777394762456240226303 rfl
  have hInt118 : (687922832123906187589826775826858982551902819370330225544882484897966700803066158599932266385064339610414965976006783881024707827075912639831229374005250651841738329 : Int) * 1099511627776 ≤ (3900872769323 : Int) * 193899980250868539249813345672554757933248353070208816979039500308975861981575664698270101443009516517969587859167311597134958689313805573790105600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48491339026258137282988288580555686078847691410520898085680409406455100574472447057731899357505362172074197268585193135702482264994034076871863822605237543759773696 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) / ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2))))) + ((q11EdgeS002G020082F03LogUp - q11EdgeS002G020082F03LogDown) / q11EdgeS002G020082F03LogDown)) + ((q11EdgeS002G020082F03LogK : Rat) * L2.hi))) = N3.frac (3900872769323) 1099511627776 := root129_rup_cert (3900872769323 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G020082F03LogPositive.lo = N3.frac (3900872769321) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G020082F03LogPositive.hi = N3.frac (3900872769323) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3900872769321 : Int) * 1099511627776 = (3900872769321 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) / ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2))))) + ((q11EdgeS002G020082F03LogK : Rat) * L2.lo))) = q11EdgeS002G020082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3900872769323 : Int) * 1099511627776 = (3900872769323 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082F03LogY * q11EdgeS002G020082F03LogP6) / ((1 : Rat) - (q11EdgeS002G020082F03LogY ^ 2))))) + ((q11EdgeS002G020082F03LogUp - q11EdgeS002G020082F03LogDown) / q11EdgeS002G020082F03LogDown)) + ((q11EdgeS002G020082F03LogK : Rat) * L2.hi))) = q11EdgeS002G020082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G020082F03LogValue : QI := ⟨((3900872769321 : Rat) / 1099511627776), ((3900872769323 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082F03LogValue_exact : logI q11EdgeS002G020082F03LogArgument = q11EdgeS002G020082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082F03LogArgument q11EdgeS002G020082F03LogK q11EdgeS002G020082F03LogPositive q11EdgeS002G020082F03LogValue q11EdgeS002G020082F03LogK_exact q11EdgeS002G020082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F03LogArgument = N3.frac (54927022450007585368161204757242888727846921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (54927022450007585368161204757242888727846921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54927022450007585368161204757242888727846920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082F03LogPositive.lo = N3.frac (3900872769321) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G020082F03LogPositive.hi = N3.frac (3900872769323) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G020082F03LogValue.lo = N3.frac (3900872769321) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G020082F03LogValue.hi = N3.frac (3900872769323) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3900872769321 : Int) * 1099511627776 = (3900872769321 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G020082F03LogPositive.lo = q11EdgeS002G020082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3900872769323 : Int) * 1099511627776 = (3900872769323 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G020082F03LogPositive.hi = q11EdgeS002G020082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082F03AtanMagnitude : Rat := ((7407978339161073905661 : Rat) / 221086807675000000000)
def q11EdgeS002G020082F03AtanReduced : Rat := ((221086807675000000000 : Rat) / 7407978339161073905661)
def q11EdgeS002G020082F03AtanRatio : Rat := ((221086807675000000000 : Rat) / 7407978339161073905661)
def q11EdgeS002G020082F03AtanDown : Rat := ((8203571361 : Rat) / 274877906944)
def q11EdgeS002G020082F03AtanUp : Rat := ((32814285445 : Rat) / 1099511627776)
def q11EdgeS002G020082F03AtanIndex : Nat := 0
theorem q11EdgeS002G020082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082F03AtanArgument = q11EdgeS002G020082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082F03AtanArgument = N3.frac (7407978339161073905661) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (7407978339161073905661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7407978339161073905661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082F03AtanMagnitude = N3.frac (7407978339161073905661) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7407978339161073905661 : Int) * 221086807675000000000 = (7407978339161073905661 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082F03AtanArgument = q11EdgeS002G020082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082F03AtanMagnitude = q11EdgeS002G020082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G020082F03AtanMagnitude = N3.frac (7407978339161073905661) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (7407978339161073905661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7186891531486073905660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7407978339161073905661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7407978339161073905661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (7407978339161073905661 : Int) = (221086807675000000000 : Int) * 1 * (7407978339161073905661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082F03AtanMagnitude) = N3.frac (221086807675000000000) (7407978339161073905661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082F03AtanReduced = N3.frac (221086807675000000000) (7407978339161073905661) := rfl
  have hInt14 : (7407978339161073905661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7407978339161073905661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 7407978339161073905661 = (221086807675000000000 : Int) * 7407978339161073905661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082F03AtanMagnitude) = q11EdgeS002G020082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082F03AtanIndex_exact : atIdx q11EdgeS002G020082F03AtanReduced = q11EdgeS002G020082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G020082F03AtanReduced = N3.frac (221086807675000000000) (7407978339161073905661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7407978339161073905661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7407978339161073905660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (221086807675000000000 : Int) * 8 < (1 : Int) * 7407978339161073905661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5639283877761073905660 rfl
  have hBridge13 : q11EdgeS002G020082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082F03AtanIndex]
theorem q11EdgeS002G020082F03AtanRatio_exact : (q11EdgeS002G020082F03AtanReduced - (q11EdgeS002G020082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082F03AtanReduced * ((q11EdgeS002G020082F03AtanIndex : Rat) / 4)) = q11EdgeS002G020082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G020082F03AtanReduced = N3.frac (221086807675000000000) (7407978339161073905661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7407978339161073905661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7407978339161073905661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 1 - (0 : Int) * 7407978339161073905661) * (7407978339161073905661 : Int) = (221086807675000000000 : Int) * 7407978339161073905661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082F03AtanReduced - ((q11EdgeS002G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (221086807675000000000) (7407978339161073905661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7407978339161073905661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7407978339161073905661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082F03AtanReduced * ((q11EdgeS002G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082F03AtanReduced * ((q11EdgeS002G020082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7407978339161073905661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7407978339161073905661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (221086807675000000000 : Int) * 1 * (7407978339161073905661 : Int) = (221086807675000000000 : Int) * 7407978339161073905661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082F03AtanReduced - ((q11EdgeS002G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082F03AtanReduced * ((q11EdgeS002G020082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221086807675000000000) (7407978339161073905661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082F03AtanRatio = N3.frac (221086807675000000000) (7407978339161073905661) := rfl
  have hInt35 : (7407978339161073905661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7407978339161073905661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (221086807675000000000 : Int) * 7407978339161073905661 = (221086807675000000000 : Int) * 7407978339161073905661 := rfl
  have hBridge38 : ((q11EdgeS002G020082F03AtanReduced - ((q11EdgeS002G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082F03AtanReduced * ((q11EdgeS002G020082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082F03AtanDown_exact : rdn q11EdgeS002G020082F03AtanRatio = q11EdgeS002G020082F03AtanDown := by
  have hBridge1 : q11EdgeS002G020082F03AtanRatio = N3.frac (221086807675000000000) (7407978339161073905661) := rfl
  have hInt2 : 0 < (7407978339161073905661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32814285444 : Int) * 7407978339161073905661 ≤ (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2338177346860018501516 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 < ((32814285444 : Int)+1) * 7407978339161073905661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5069800992301055404144 rfl
  have hBridge5 : (rdn q11EdgeS002G020082F03AtanRatio) = N3.frac (32814285444) 1099511627776 := root129_rdn_cert (32814285444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32814285444 : Int) * 274877906944 = (8203571361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082F03AtanRatio) = q11EdgeS002G020082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082F03AtanUp_exact : rup q11EdgeS002G020082F03AtanRatio = q11EdgeS002G020082F03AtanUp := by
  have hBridge1 : q11EdgeS002G020082F03AtanRatio = N3.frac (221086807675000000000) (7407978339161073905661) := rfl
  have hInt2 : 0 < (7407978339161073905661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32814285445 : Int)-1) * 7407978339161073905661 < (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2338177346860018501515 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 ≤ (32814285445 : Int) * 7407978339161073905661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5069800992301055404145 rfl
  have hBridge5 : (rup q11EdgeS002G020082F03AtanRatio) = N3.frac (32814285445) 1099511627776 := root129_rup_cert (32814285445 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082F03AtanUp = N3.frac (32814285445) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32814285445 : Int) * 1099511627776 = (32814285445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082F03AtanRatio) = q11EdgeS002G020082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082F03AtanH0 : Rat := ((947829433720615341379312991865399029018649334921471739442363606019711573352448859168293018229836672469420057916803357 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G020082F03AtanH1 : Rat := ((12541439980089815447044395259878280205998874728589972458677005440504521333616391246861890157929 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G020082F03AtanH2 : Rat := ((33193537537773355119161036273700243309182725440646314432782371914926237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G020082F03AtanH3 : Rat := ((62755425720311936900095021150455889595512797575 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G020082F03AtanH4 : Rat := ((830530813737382383079607 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G020082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082F03AtanP1 : Rat := ((67298583075019392321 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G020082F03AtanP2 : Rat := ((4529099283905286607076671510212113767041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G020082F03AtanP3 : Rat := ((304801964412910770905188621975977080908097523519333978292161 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G020082F03AtanP4 : Rat := ((20512740323471379935860455166808815112112503428609276905440635653988323617895681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G020082F03AtanP5 : Rat := ((1380478358755438824643335414484825191822619615824767490191076729722068343531983230964049189390465601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G020082F03AtanP6 : Rat := ((92904237509969324027806404266979912769595734659456410395834395489820087789293212978642687203162129843168752778274049921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G020082F03AtanH6_exact : hsum (-q11EdgeS002G020082F03AtanDown ^ 2) 6 0 = q11EdgeS002G020082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge8 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (-67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082F03AtanH5_exact : hsum (-q11EdgeS002G020082F03AtanDown ^ 2) 5 1 = q11EdgeS002G020082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge8 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (-67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-67298583075019392321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH6)) = q11EdgeS002G020082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F03AtanDown ^ 2) 5 0 q11EdgeS002G020082F03AtanH6 q11EdgeS002G020082F03AtanH5 q11EdgeS002G020082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70158828691682c1 : q11EdgeS002G020082F03AtanH4 = N3.frac (830530813737382383079607) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanH4_exact : hsum (-q11EdgeS002G020082F03AtanDown ^ 2) 4 2 = q11EdgeS002G020082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge8 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (-67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F03AtanH4 = N3.frac (830530813737382383079607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_70158828691682c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-67298583075019392321 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-67298583075019392321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH5) = N3.frac (-67298583075019392321) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-67298583075019392321 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830530813737382383079607 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH5)) = N3.frac (830530813737382383079607) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830530813737382383079607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830530813737382383079607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH5)) = q11EdgeS002G020082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F03AtanDown ^ 2) 4 1 q11EdgeS002G020082F03AtanH5 q11EdgeS002G020082F03AtanH4 q11EdgeS002G020082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d4d86711faa886af : q11EdgeS002G020082F03AtanH3 = N3.frac (62755425720311936900095021150455889595512797575) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanH3_exact : hsum (-q11EdgeS002G020082F03AtanDown ^ 2) 3 3 = q11EdgeS002G020082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge8 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (-67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F03AtanH3 = N3.frac (62755425720311936900095021150455889595512797575) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d4d86711faa886af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F03AtanH4 = N3.frac (830530813737382383079607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_70158828691682c1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-67298583075019392321 : Int) * (830530813737382383079607 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-6210394107185409495651643617413772189721983 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH4) = N3.frac (-6210394107185409495651643617413772189721983) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-6210394107185409495651643617413772189721983 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62755425720311936900095021150455889595512797575 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH4)) = N3.frac (62755425720311936900095021150455889595512797575) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62755425720311936900095021150455889595512797575 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62755425720311936900095021150455889595512797575 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH4)) = q11EdgeS002G020082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F03AtanDown ^ 2) 3 2 q11EdgeS002G020082F03AtanH4 q11EdgeS002G020082F03AtanH3 q11EdgeS002G020082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f26abaf3b440f08 : q11EdgeS002G020082F03AtanH2 = N3.frac (33193537537773355119161036273700243309182725440646314432782371914926237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanH2_exact : hsum (-q11EdgeS002G020082F03AtanDown ^ 2) 2 4 = q11EdgeS002G020082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge8 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (-67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F03AtanH2 = N3.frac (33193537537773355119161036273700243309182725440646314432782371914926237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7f26abaf3b440f08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F03AtanH3 = N3.frac (62755425720311936900095021150455889595512797575) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d4d86711faa886af
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-67298583075019392321 : Int) * (62755425720311936900095021150455889595512797575 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-4223351231246621573745262701588336147647297584734172787455182421575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH3) = N3.frac (-4223351231246621573745262701588336147647297584734172787455182421575) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-4223351231246621573745262701588336147647297584734172787455182421575 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33193537537773355119161036273700243309182725440646314432782371914926237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH3)) = N3.frac (33193537537773355119161036273700243309182725440646314432782371914926237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33193537537773355119161036273700243309182725440646314432782371914926237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33193537537773355119161036273700243309182725440646314432782371914926237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH3)) = q11EdgeS002G020082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F03AtanDown ^ 2) 2 3 q11EdgeS002G020082F03AtanH3 q11EdgeS002G020082F03AtanH2 q11EdgeS002G020082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1ed173e35e864c51 : q11EdgeS002G020082F03AtanH1 = N3.frac (12541439980089815447044395259878280205998874728589972458677005440504521333616391246861890157929) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanH1_exact : hsum (-q11EdgeS002G020082F03AtanDown ^ 2) 1 5 = q11EdgeS002G020082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge8 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (-67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F03AtanH1 = N3.frac (12541439980089815447044395259878280205998874728589972458677005440504521333616391246861890157929) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1ed173e35e864c51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F03AtanH2 = N3.frac (33193537537773355119161036273700243309182725440646314432782371914926237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7f26abaf3b440f08
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-67298583075019392321 : Int) * (33193537537773355119161036273700243309182725440646314432782371914926237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-2233878043539614789743393574496422026056858797398281747206575839489157641920954409279226077 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH2) = N3.frac (-2233878043539614789743393574496422026056858797398281747206575839489157641920954409279226077) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-2233878043539614789743393574496422026056858797398281747206575839489157641920954409279226077 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12541439980089815447044395259878280205998874728589972458677005440504521333616391246861890157929 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH2)) = N3.frac (12541439980089815447044395259878280205998874728589972458677005440504521333616391246861890157929) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12541439980089815447044395259878280205998874728589972458677005440504521333616391246861890157929 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12541439980089815447044395259878280205998874728589972458677005440504521333616391246861890157929 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH2)) = q11EdgeS002G020082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F03AtanDown ^ 2) 1 4 q11EdgeS002G020082F03AtanH2 q11EdgeS002G020082F03AtanH1 q11EdgeS002G020082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_20dd901389183ea9 : q11EdgeS002G020082F03AtanH0 = N3.frac (947829433720615341379312991865399029018649334921471739442363606019711573352448859168293018229836672469420057916803357) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanH0_exact : hsum (-q11EdgeS002G020082F03AtanDown ^ 2) 0 6 = q11EdgeS002G020082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge8 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (-67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F03AtanH0 = N3.frac (947829433720615341379312991865399029018649334921471739442363606019711573352448859168293018229836672469420057916803357) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_20dd901389183ea9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F03AtanH1 = N3.frac (12541439980089815447044395259878280205998874728589972458677005440504521333616391246861890157929) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1ed173e35e864c51
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-67298583075019392321 : Int) * (12541439980089815447044395259878280205998874728589972458677005440504521333616391246861890157929 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-281340380126814666151410544306678166081891274103071005142204019951106774202771168862763528331610137489428099954403 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH1) = N3.frac (-281340380126814666151410544306678166081891274103071005142204019951106774202771168862763528331610137489428099954403) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-281340380126814666151410544306678166081891274103071005142204019951106774202771168862763528331610137489428099954403 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947829433720615341379312991865399029018649334921471739442363606019711573352448859168293018229836672469420057916803357 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH1)) = N3.frac (947829433720615341379312991865399029018649334921471739442363606019711573352448859168293018229836672469420057916803357) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947829433720615341379312991865399029018649334921471739442363606019711573352448859168293018229836672469420057916803357 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947829433720615341379312991865399029018649334921471739442363606019711573352448859168293018229836672469420057916803357 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082F03AtanDown ^ 2)) * q11EdgeS002G020082F03AtanH1)) = q11EdgeS002G020082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F03AtanDown ^ 2) 0 5 q11EdgeS002G020082F03AtanH1 q11EdgeS002G020082F03AtanH0 q11EdgeS002G020082F03AtanH1_exact hBridge33
theorem q11EdgeS002G020082F03AtanP0_exact : (q11EdgeS002G020082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G020082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b7ebde63d6f77bae : q11EdgeS002G020082F03AtanP1 = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanP1_exact : (q11EdgeS002G020082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G020082F03AtanP1 = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b7ebde63d6f77bae
  have hBridge2 : q11EdgeS002G020082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge10 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (67298583075019392321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F03AtanP0 * (q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67298583075019392321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (67298583075019392321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F03AtanP0 * (q11EdgeS002G020082F03AtanDown ^ 2)) = q11EdgeS002G020082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03AtanDown ^ 2) 0 q11EdgeS002G020082F03AtanP0 q11EdgeS002G020082F03AtanP1 q11EdgeS002G020082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_adfa6c7ca0135ae3 : q11EdgeS002G020082F03AtanP2 = N3.frac (4529099283905286607076671510212113767041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanP2_exact : (q11EdgeS002G020082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G020082F03AtanP2 = N3.frac (4529099283905286607076671510212113767041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_adfa6c7ca0135ae3
  have hBridge2 : q11EdgeS002G020082F03AtanP1 = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b7ebde63d6f77bae
  have hBridge3 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge10 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67298583075019392321 : Int) * (67298583075019392321 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (4529099283905286607076671510212113767041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F03AtanP1 * (q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (4529099283905286607076671510212113767041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4529099283905286607076671510212113767041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (4529099283905286607076671510212113767041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F03AtanP1 * (q11EdgeS002G020082F03AtanDown ^ 2)) = q11EdgeS002G020082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03AtanDown ^ 2) 1 q11EdgeS002G020082F03AtanP1 q11EdgeS002G020082F03AtanP2 q11EdgeS002G020082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e80480ab49d28ab4 : q11EdgeS002G020082F03AtanP3 = N3.frac (304801964412910770905188621975977080908097523519333978292161) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanP3_exact : (q11EdgeS002G020082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G020082F03AtanP3 = N3.frac (304801964412910770905188621975977080908097523519333978292161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e80480ab49d28ab4
  have hBridge2 : q11EdgeS002G020082F03AtanP2 = N3.frac (4529099283905286607076671510212113767041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_adfa6c7ca0135ae3
  have hBridge3 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge10 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4529099283905286607076671510212113767041 : Int) * (67298583075019392321 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (304801964412910770905188621975977080908097523519333978292161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F03AtanP2 * (q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (304801964412910770905188621975977080908097523519333978292161) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304801964412910770905188621975977080908097523519333978292161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (304801964412910770905188621975977080908097523519333978292161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F03AtanP2 * (q11EdgeS002G020082F03AtanDown ^ 2)) = q11EdgeS002G020082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03AtanDown ^ 2) 2 q11EdgeS002G020082F03AtanP2 q11EdgeS002G020082F03AtanP3 q11EdgeS002G020082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_33d4ab949ae07621 : q11EdgeS002G020082F03AtanP4 = N3.frac (20512740323471379935860455166808815112112503428609276905440635653988323617895681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanP4_exact : (q11EdgeS002G020082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G020082F03AtanP4 = N3.frac (20512740323471379935860455166808815112112503428609276905440635653988323617895681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_33d4ab949ae07621
  have hBridge2 : q11EdgeS002G020082F03AtanP3 = N3.frac (304801964412910770905188621975977080908097523519333978292161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e80480ab49d28ab4
  have hBridge3 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge10 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304801964412910770905188621975977080908097523519333978292161 : Int) * (67298583075019392321 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (20512740323471379935860455166808815112112503428609276905440635653988323617895681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F03AtanP3 * (q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (20512740323471379935860455166808815112112503428609276905440635653988323617895681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20512740323471379935860455166808815112112503428609276905440635653988323617895681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (20512740323471379935860455166808815112112503428609276905440635653988323617895681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F03AtanP3 * (q11EdgeS002G020082F03AtanDown ^ 2)) = q11EdgeS002G020082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03AtanDown ^ 2) 3 q11EdgeS002G020082F03AtanP3 q11EdgeS002G020082F03AtanP4 q11EdgeS002G020082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9b6f7df0d89c2ff4 : q11EdgeS002G020082F03AtanP5 = N3.frac (1380478358755438824643335414484825191822619615824767490191076729722068343531983230964049189390465601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanP5_exact : (q11EdgeS002G020082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G020082F03AtanP5 = N3.frac (1380478358755438824643335414484825191822619615824767490191076729722068343531983230964049189390465601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9b6f7df0d89c2ff4
  have hBridge2 : q11EdgeS002G020082F03AtanP4 = N3.frac (20512740323471379935860455166808815112112503428609276905440635653988323617895681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_33d4ab949ae07621
  have hBridge3 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge10 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20512740323471379935860455166808815112112503428609276905440635653988323617895681 : Int) * (67298583075019392321 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1380478358755438824643335414484825191822619615824767490191076729722068343531983230964049189390465601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F03AtanP4 * (q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (1380478358755438824643335414484825191822619615824767490191076729722068343531983230964049189390465601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1380478358755438824643335414484825191822619615824767490191076729722068343531983230964049189390465601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1380478358755438824643335414484825191822619615824767490191076729722068343531983230964049189390465601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F03AtanP4 * (q11EdgeS002G020082F03AtanDown ^ 2)) = q11EdgeS002G020082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03AtanDown ^ 2) 4 q11EdgeS002G020082F03AtanP4 q11EdgeS002G020082F03AtanP5 q11EdgeS002G020082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c23c755cb62a4fe5 : q11EdgeS002G020082F03AtanP6 = N3.frac (92904237509969324027806404266979912769595734659456410395834395489820087789293212978642687203162129843168752778274049921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanP6_exact : (q11EdgeS002G020082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G020082F03AtanP6 = N3.frac (92904237509969324027806404266979912769595734659456410395834395489820087789293212978642687203162129843168752778274049921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c23c755cb62a4fe5
  have hBridge2 : q11EdgeS002G020082F03AtanP5 = N3.frac (1380478358755438824643335414484825191822619615824767490191076729722068343531983230964049189390465601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9b6f7df0d89c2ff4
  have hBridge3 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8203571361 : Int) * (8203571361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (67298583075019392321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F03AtanDown ^ 2) = (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanDown) := pow_two q11EdgeS002G020082F03AtanDown
  have hBridge10 : (q11EdgeS002G020082F03AtanDown ^ 2) = N3.frac (67298583075019392321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1380478358755438824643335414484825191822619615824767490191076729722068343531983230964049189390465601 : Int) * (67298583075019392321 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (92904237509969324027806404266979912769595734659456410395834395489820087789293212978642687203162129843168752778274049921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F03AtanP5 * (q11EdgeS002G020082F03AtanDown ^ 2)) = N3.frac (92904237509969324027806404266979912769595734659456410395834395489820087789293212978642687203162129843168752778274049921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92904237509969324027806404266979912769595734659456410395834395489820087789293212978642687203162129843168752778274049921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (92904237509969324027806404266979912769595734659456410395834395489820087789293212978642687203162129843168752778274049921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F03AtanP5 * (q11EdgeS002G020082F03AtanDown ^ 2)) = q11EdgeS002G020082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F03AtanDown ^ 2) 5 q11EdgeS002G020082F03AtanP5 q11EdgeS002G020082F03AtanP6 q11EdgeS002G020082F03AtanP5_exact hBridge19
def q11EdgeS002G020082F03AtanSeries : QI := ⟨((7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351 : Rat) / (5005 * 2 ^ 494)), ((7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G020082F03AtanShifted : QI := ⟨((7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351 : Rat) / (5005 * 2 ^ 494)), ((7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G020082F03AtanPositive : QI := ⟨((7523910192456753487664419828545379285791698650113275768286436084061541672157851929533718746817407658161312244671982499050153403153617944148439437906055060540134681507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7523910192461194195482130104406236114489733011284606043829366708863410681218009988900646005909592122172882731229501266161467832657746928261546532585875401996416685149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G020082F03AtanValue : QI := ⟨((1694304277975 : Rat) / 1099511627776), ((1694304277977 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_51eb0142883c451d : q11EdgeS002G020082F03AtanSeries.lo = N3.frac (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f6f9165480f6080 : q11EdgeS002G020082F03AtanSeries.hi = N3.frac (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanSeries_exact : atser q11EdgeS002G020082F03AtanRatio = q11EdgeS002G020082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082F03AtanRatio q11EdgeS002G020082F03AtanDown q11EdgeS002G020082F03AtanUp q11EdgeS002G020082F03AtanH0 q11EdgeS002G020082F03AtanP6 q11EdgeS002G020082F03AtanSeries
    q11EdgeS002G020082F03AtanDown_exact q11EdgeS002G020082F03AtanUp_exact q11EdgeS002G020082F03AtanH0_exact q11EdgeS002G020082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F03AtanDown = N3.frac (8203571361) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G020082F03AtanUp = N3.frac (32814285445) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082F03AtanH0 = N3.frac (947829433720615341379312991865399029018649334921471739442363606019711573352448859168293018229836672469420057916803357) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_20dd901389183ea9
  have hBridge7 : q11EdgeS002G020082F03AtanP6 = N3.frac (92904237509969324027806404266979912769595734659456410395834395489820087789293212978642687203162129843168752778274049921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c23c755cb62a4fe5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (8203571361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8203571361 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (8203571361 : Int) * (947829433720615341379312991865399029018649334921471739442363606019711573352448859168293018229836672469420057916803357 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (7775586397583287689836570297922213441294599618863482745660228188491993064634400220290130883606539041977671535405249340153858877 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanH0) = N3.frac (7775586397583287689836570297922213441294599618863482745660228188491993064634400220290130883606539041977671535405249340153858877) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8203571361 : Int) * (92904237509969324027806404266979912769595734659456410395834395489820087789293212978642687203162129843168752778274049921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (762146542152326298583041785696984610358933760400071696151129720539035639230751604423266653391942037021182601781938178941399912481 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanP6) = N3.frac (762146542152326298583041785696984610358933760400071696151129720539035639230751604423266653391942037021182601781938178941399912481) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (762146542152326298583041785696984610358933760400071696151129720539035639230751604423266653391942037021182601781938178941399912481 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (762146542152326298583041785696984610358933760400071696151129720539035639230751604423266653391942037021182601781938178941399912481 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanP6) / (13 : Rat)) = N3.frac (762146542152326298583041785696984610358933760400071696151129720539035639230751604423266653391942037021182601781938178941399912481) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((7775586397583287689836570297922213441294599618863482745660228188491993064634400220290130883606539041977671535405249340153858877 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (762146542152326298583041785696984610358933760400071696151129720539035639230751604423266653391942037021182601781938178941399912481 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanH0) - ((q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanP6) / (13 : Rat))) = N3.frac (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((7775586397583287689836570297922213441294599618863482745660228188491993064634400220290130883606539041977671535405249340153858877 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (762146542152326298583041785696984610358933760400071696151129720539035639230751604423266653391942037021182601781938178941399912481 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7637587066429724577804002238864648976188601664592876184560514619617813742764385182326825091627140595515699181461645614167099731910941271498838814818721 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanH0) + ((q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanP6) / (13 : Rat))) = N3.frac (7637587066429724577804002238864648976188601664592876184560514619617813742764385182326825091627140595515699181461645614167099731910941271498838814818721) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32814285445 : Int) * 274877906944 - (8203571361 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G020082F03AtanUp - q11EdgeS002G020082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((7637587066429724577804002238864648976188601664592876184560514619617813742764385182326825091627140595515699181461645614167099731910941271498838814818721 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanH0) + ((q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G020082F03AtanUp - q11EdgeS002G020082F03AtanDown)) = N3.frac (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082F03AtanSeries.lo = N3.frac (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51eb0142883c451d
  have hBridge52 : q11EdgeS002G020082F03AtanSeries.hi = N3.frac (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6f6f9165480f6080
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanH0) - ((q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanP6) / (13 : Rat))) = q11EdgeS002G020082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanH0) + ((q11EdgeS002G020082F03AtanDown * q11EdgeS002G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G020082F03AtanUp - q11EdgeS002G020082F03AtanDown)) = q11EdgeS002G020082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_62948b6c210d4698 : q11EdgeS002G020082F03AtanShifted.lo = N3.frac (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00fb8e32bf0ad1d0 : q11EdgeS002G020082F03AtanShifted.hi = N3.frac (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanShifted_exact : atanS q11EdgeS002G020082F03AtanReduced = q11EdgeS002G020082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082F03AtanReduced q11EdgeS002G020082F03AtanRatio q11EdgeS002G020082F03AtanIndex q11EdgeS002G020082F03AtanSeries q11EdgeS002G020082F03AtanShifted
    q11EdgeS002G020082F03AtanIndex_exact q11EdgeS002G020082F03AtanRatio_exact q11EdgeS002G020082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F03AtanSeries.lo = N3.frac (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51eb0142883c451d
  have hBridge5 : q11EdgeS002G020082F03AtanSeries.hi = N3.frac (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6f6f9165480f6080
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082F03AtanSeries.lo) = N3.frac (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082F03AtanSeries.hi) = N3.frac (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082F03AtanShifted.lo = N3.frac (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_62948b6c210d4698
  have hBridge17 : q11EdgeS002G020082F03AtanShifted.hi = N3.frac (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00fb8e32bf0ad1d0
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082F03AtanSeries.lo) = q11EdgeS002G020082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082F03AtanSeries.hi) = q11EdgeS002G020082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1ba61ad0d3e33bfb : q11EdgeS002G020082F03AtanPositive.lo = N3.frac (7523910192456753487664419828545379285791698650113275768286436084061541672157851929533718746817407658161312244671982499050153403153617944148439437906055060540134681507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_203ed711599baf09 : q11EdgeS002G020082F03AtanPositive.hi = N3.frac (7523910192461194195482130104406236114489733011284606043829366708863410681218009988900646005909592122172882731229501266161467832657746928261546532585875401996416685149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F03AtanPositive_exact : atanP q11EdgeS002G020082F03AtanMagnitude = q11EdgeS002G020082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082F03AtanMagnitude q11EdgeS002G020082F03AtanReduced q11EdgeS002G020082F03AtanShifted q11EdgeS002G020082F03AtanPositive
    q11EdgeS002G020082F03AtanReduced_exact q11EdgeS002G020082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F03AtanMagnitude = N3.frac (7407978339161073905661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (7407978339161073905661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7186891531486073905660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082F03AtanShifted.lo = N3.frac (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_62948b6c210d4698
  have hBridge24 : q11EdgeS002G020082F03AtanShifted.hi = N3.frac (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00fb8e32bf0ad1d0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (7637587066662545557970371038045408378331287277037034585215876340687180683365927559095308714426986112880331926782069065088018914026611075092516661428641 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7523910192456753487664419828545379285791698650113275768286436084061541672157851929533718746817407658161312244671982499050153403153617944148439437906055060540134681507 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082F03AtanShifted.hi) = N3.frac (7523910192456753487664419828545379285791698650113275768286436084061541672157851929533718746817407658161312244671982499050153403153617944148439437906055060540134681507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (7637587066429724577217149401407357726279659489606198034584135624109758536728015297511767649419461860109783858349850245660789128538848873713960882208351 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7523910192461194195482130104406236114489733011284606043829366708863410681218009988900646005909592122172882731229501266161467832657746928261546532585875401996416685149 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082F03AtanShifted.lo) = N3.frac (7523910192461194195482130104406236114489733011284606043829366708863410681218009988900646005909592122172882731229501266161467832657746928261546532585875401996416685149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082F03AtanPositive.lo = N3.frac (7523910192456753487664419828545379285791698650113275768286436084061541672157851929533718746817407658161312244671982499050153403153617944148439437906055060540134681507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ba61ad0d3e33bfb
  have hBridge46 : q11EdgeS002G020082F03AtanPositive.hi = N3.frac (7523910192461194195482130104406236114489733011284606043829366708863410681218009988900646005909592122172882731229501266161467832657746928261546532585875401996416685149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_203ed711599baf09
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7523910192456753487664419828545379285791698650113275768286436084061541672157851929533718746817407658161312244671982499050153403153617944148439437906055060540134681507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7523910192456753487664419828545379285791698650113275768286436084061541672157851929533718746817407658161312244671982499050153403153617944148439437906055060540134681507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082F03AtanShifted.hi) = q11EdgeS002G020082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7523910192461194195482130104406236114489733011284606043829366708863410681218009988900646005909592122172882731229501266161467832657746928261546532585875401996416685149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7523910192461194195482130104406236114489733011284606043829366708863410681218009988900646005909592122172882731229501266161467832657746928261546532585875401996416685149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082F03AtanShifted.lo) = q11EdgeS002G020082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082F03AtanValue_exact : atanI q11EdgeS002G020082F03AtanArgument = q11EdgeS002G020082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082F03AtanArgument q11EdgeS002G020082F03AtanMagnitude q11EdgeS002G020082F03AtanPositive q11EdgeS002G020082F03AtanValue
    q11EdgeS002G020082F03AtanMagnitude_exact q11EdgeS002G020082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F03AtanArgument = N3.frac (7407978339161073905661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (7407978339161073905661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7407978339161073905661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082F03AtanPositive.lo = N3.frac (7523910192456753487664419828545379285791698650113275768286436084061541672157851929533718746817407658161312244671982499050153403153617944148439437906055060540134681507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ba61ad0d3e33bfb
  have hBridge10 : q11EdgeS002G020082F03AtanPositive.hi = N3.frac (7523910192461194195482130104406236114489733011284606043829366708863410681218009988900646005909592122172882731229501266161467832657746928261546532585875401996416685149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_203ed711599baf09
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1694304277975 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7523910192456753487664419828545379285791698650113275768286436084061541672157851929533718746817407658161312244671982499050153403153617944148439437906055060540134681507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1370563921282417500553047793631728147271620418837958682262365623047243266951504317458033243234078653312922935796133673597671466522787804914218341165709442032894738432 rfl
  have hInt13 : (7523910192456753487664419828545379285791698650113275768286436084061541672157851929533718746817407658161312244671982499050153403153617944148439437906055060540134681507 : Int) * 1099511627776 < ((1694304277975 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3512045920696189098842231623591646027813296363673972758378284559116814718296285347761383021088664257829243873660941372524740132938099028822651137234290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G020082F03AtanPositive.lo) = N3.frac (1694304277975) 1099511627776 := root129_rdn_cert (1694304277975 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1694304277977 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7523910192461194195482130104406236114489733011284606043829366708863410681218009988900646005909592122172882731229501266161467832657746928261546532585875401996416685149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1370563960432044994090459780269305195256344921844280686965427079745665044079149356072453043931292315188542404569040398516919702325526339600762036598469607343075098623 rfl
  have hInt17 : (7523910192461194195482130104406236114489733011284606043829366708863410681218009988900646005909592122172882731229501266161467832657746928261546532585875401996416685149 : Int) * 1099511627776 ≤ (1694304277977 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3512045881546561605304819636954068979828571860667650753675223102418392941168640309146963220391450595953624404888034647605491897135360494136107441801530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G020082F03AtanPositive.hi) = N3.frac (1694304277977) 1099511627776 := root129_rup_cert (1694304277977 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082F03AtanValue.lo = N3.frac (1694304277975) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G020082F03AtanValue.hi = N3.frac (1694304277977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694304277975 : Int) * 1099511627776 = (1694304277975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082F03AtanPositive.lo) = q11EdgeS002G020082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694304277977 : Int) * 1099511627776 = (1694304277977 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082F03AtanPositive.hi) = q11EdgeS002G020082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082F03 : EV := ⟨⟨((2655447568427 : Rat) / 549755813888), ((5310895136861 : Rat) / 1099511627776)⟩, ⟨((3900872769321 : Rat) / 2199023255552), ((3900872769323 : Rat) / 2199023255552)⟩, ⟨((1694304277975 : Rat) / 1099511627776), ((1694304277977 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G020082F03AtU_exact : edge q11EdgeS002G020082F03U q11EdgeS002G020082Y = q11EdgeS002G020082F03 := by
  refine q11Edge082_exact q11EdgeS002G020082F03U q11EdgeS002G020082Y q11EdgeS002G020082F03LogArgument q11EdgeS002G020082F03AtanArgument q11EdgeS002G020082F03LogValue q11EdgeS002G020082F03AtanValue q11EdgeS002G020082F03
    q11EdgeS002G020082F03LogArgument_exact q11EdgeS002G020082F03AtanArgument_exact q11EdgeS002G020082F03LogValue_exact q11EdgeS002G020082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F03U = N3.frac (7407978339161073905661) (1257456665819175445000) := rfl
  have hBridge5 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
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
  have hInt17 : 0 < (1257456665819175445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257456665819175444999 rfl
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (7407978339161073905661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7407978339161073905661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082F03LogValue.lo = N3.frac (3900872769321) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G020082F03LogValue.hi = N3.frac (3900872769323) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3900872769321 : Int) * (2199023255552 : Int) = (3900872769321 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.lo) = N3.frac (3900872769321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3900872769323 : Int) * (2199023255552 : Int) = (3900872769323 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.hi) = N3.frac (3900872769323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082F03AtanValue.lo = N3.frac (1694304277975) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G020082F03AtanValue.hi = N3.frac (1694304277977) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3900872769321 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1701849513769 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.lo) - (1 : Rat)) = N3.frac (1701849513769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7407978339161073905661 : Int) * (1701849513769 : Int) * (2765176450985246508012158320640000 : Int) = (12607264334512557797721046626546309 : Int) * 1257456665819175445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.lo) - (1 : Rat))) = N3.frac (12607264334512557797721046626546309) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (1694304277975 : Int) * (4320588204664447668768997376 : Int) = (1170588512648714260806640625 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082F03AtanValue.lo) = N3.frac (1170588512648714260806640625) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12607264334512557797721046626546309 : Int) * 4320588204664447668768997376 + (1170588512648714260806640625 : Int) * 2765176450985246508012158320640000) * (2765176450985246508012158320640000 : Int) = (13356440982607734924637296626546309 : Int) * 2765176450985246508012158320640000 * 4320588204664447668768997376 := rfl
  have hBridge57 : ((q11EdgeS002G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F03AtanValue.lo)) = N3.frac (13356440982607734924637296626546309) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3900872769323 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1701849513771 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.hi) - (1 : Rat)) = N3.frac (1701849513771) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7407978339161073905661 : Int) * (1701849513771 : Int) * (2765176450985246508012158320640000 : Int) = (12607264334527373754399368774357631 : Int) * 1257456665819175445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.hi) - (1 : Rat))) = N3.frac (12607264334527373754399368774357631) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (1694304277977 : Int) * (4320588204664447668768997376 : Int) = (1170588512650096053354609375 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082F03AtanValue.hi) = N3.frac (1170588512650096053354609375) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12607264334527373754399368774357631 : Int) * 4320588204664447668768997376 + (1170588512650096053354609375 : Int) * 2765176450985246508012158320640000) * (2765176450985246508012158320640000 : Int) = (13356440982623435228546318774357631 : Int) * 2765176450985246508012158320640000 * 4320588204664447668768997376 := rfl
  have hBridge77 : ((q11EdgeS002G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F03AtanValue.hi)) = N3.frac (13356440982623435228546318774357631) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2765176450985246508012158320640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5310895136854 : Int) * 2765176450985246508012158320640000 ≤ (13356440982607734924637296626546309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358755972121528462798168768118784 rfl
  have hInt80 : (13356440982607734924637296626546309 : Int) * 1099511627776 < ((5310895136854 : Int)+1) * 2765176450985246508012158320640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2406420478863718045213989552521215 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F03AtanValue.lo))) = N3.frac (5310895136854) 1099511627776 := root129_rdn_cert (5310895136854 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2765176450985246508012158320640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5310895136861 : Int)-1) * 2765176450985246508012158320640000 < (13356440982623435228546318774357631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030363973796886967187546786758655 rfl
  have hInt84 : (13356440982623435228546318774357631 : Int) * 1099511627776 ≤ (5310895136861 : Int) * 2765176450985246508012158320640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1734812477188359540824611533881344 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F03AtanValue.hi))) = N3.frac (5310895136861) 1099511627776 := root129_rup_cert (5310895136861 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082F03.g.lo = N3.frac (2655447568427) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5310895136854 : Int) * 549755813888 = (2655447568427 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F03AtanValue.lo))) = q11EdgeS002G020082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082F03.g.hi = N3.frac (5310895136861) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5310895136861 : Int) * 1099511627776 = (5310895136861 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F03AtanValue.hi))) = q11EdgeS002G020082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082F03.l.lo = N3.frac (3900872769321) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3900872769321 : Int) * 2199023255552 = (3900872769321 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.lo) = q11EdgeS002G020082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082F03.l.hi = N3.frac (3900872769323) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3900872769323 : Int) * 2199023255552 = (3900872769323 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F03LogValue.hi) = q11EdgeS002G020082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082F03.a.lo = N3.frac (1694304277975) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694304277975 : Int) * 1099511627776 = (1694304277975 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G020082F03AtanValue.lo = q11EdgeS002G020082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082F03.a.hi = N3.frac (1694304277977) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694304277977 : Int) * 1099511627776 = (1694304277977 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G020082F03AtanValue.hi = q11EdgeS002G020082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082F03_exact : edge (q11EdgeS002G020082X + frequencyEdge 3) q11EdgeS002G020082Y = q11EdgeS002G020082F03 := by
  rw [q11EdgeS002G020082F03U_exact]
  exact q11EdgeS002G020082F03AtU_exact

end Li2Lean.P0.Q11Data
end
