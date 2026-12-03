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
def q11EdgeS002G020082P06U : Rat := ((1749423342974784403161 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082P06LogArgument : Rat := ((3109361409472992580470613600769946986791921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082P06AtanArgument : Rat := ((1749423342974784403161 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082P06U_exact : q11EdgeS002G020082X - pinnedEdge 6 = q11EdgeS002G020082P06U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 32 - (32 : Int) * 1257456665819175445000) * (1257456665819175445000 : Int) = (1749423342974784403161 : Int) * 1257456665819175445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G020082X - pinnedEdge 6) = N3.frac (1749423342974784403161) (1257456665819175445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082P06U = N3.frac (1749423342974784403161) (1257456665819175445000) := rfl
  have hInt9 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1749423342974784403161 : Int) * 1257456665819175445000 = (1749423342974784403161 : Int) * 1257456665819175445000 := rfl
  have hBridge12 : (q11EdgeS002G020082X - pinnedEdge 6) = q11EdgeS002G020082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082P06LogArgument_exact : q11EdgeS002G020082P06U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082P06LogArgument := by
  have hBridge1 : q11EdgeS002G020082P06U = N3.frac (1749423342974784403161) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1749423342974784403161 : Int) * (1749423342974784403161 : Int) * (1581197266413077471910230259690948025000000 : Int) = (3060482032945070141564988600769946986791921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082P06U * q11EdgeS002G020082P06U) = N3.frac (3060482032945070141564988600769946986791921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06U ^ 2) = (q11EdgeS002G020082P06U * q11EdgeS002G020082P06U) := pow_two q11EdgeS002G020082P06U
  have hBridge8 : (q11EdgeS002G020082P06U ^ 2) = N3.frac (3060482032945070141564988600769946986791921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3060482032945070141564988600769946986791921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (3109361409472992580470613600769946986791921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082P06U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (3109361409472992580470613600769946986791921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082P06LogArgument = N3.frac (3109361409472992580470613600769946986791921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3109361409472992580470613600769946986791921 : Int) * 1581197266413077471910230259690948025000000 = (3109361409472992580470613600769946986791921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082P06U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082P06AtanArgument_exact : q11EdgeS002G020082P06U / q11EdgeS002G020082Y = q11EdgeS002G020082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G020082P06U = N3.frac (1749423342974784403161) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1749423342974784403161 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (1749423342974784403161 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082P06U / q11EdgeS002G020082Y) = N3.frac (1749423342974784403161) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082P06AtanArgument = N3.frac (1749423342974784403161) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1749423342974784403161 : Int) * 221086807675000000000 = (1749423342974784403161 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082P06U / q11EdgeS002G020082Y) = q11EdgeS002G020082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082P06LogK : Int := 1
def q11EdgeS002G020082P06LogDown : Rat := ((1081072898775 : Rat) / 1099511627776)
def q11EdgeS002G020082P06LogUp : Rat := ((135134112347 : Rat) / 137438953472)
def q11EdgeS002G020082P06LogY : Rat := ((-18438729001 : Rat) / 2180584526551)
theorem q11EdgeS002G020082P06LogK_exact : logRed q11EdgeS002G020082P06LogArgument = q11EdgeS002G020082P06LogK := by
  have hBridge1 : q11EdgeS002G020082P06LogArgument = N3.frac (3109361409472992580470613600769946986791921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-361145410346143890395825167420327364633519 : Int) * 3109361409472992580470613600769946986791921 + (710178056837868127200480097404874477534227 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082P06LogArgument.num = (3109361409472992580470613600769946986791921 : Int) ∧ q11EdgeS002G020082P06LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (-361145410346143890395825167420327364633519) (710178056837868127200480097404874477534227) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3109361409472992580470613600769946986791921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3109361409472992580470613600769946986791921 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3109361409472992580470613600769946986791921 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3162394532826154943820460519381896050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3109361409472992580470613600769946986791921 : Int) * 1 * (3162394532826154943820460519381896050000000 : Int) = (3109361409472992580470613600769946986791921 : Int) * 1581197266413077471910230259690948025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082P06LogArgument / pow2z (1 : Int)) = N3.frac (3109361409472992580470613600769946986791921) (3162394532826154943820460519381896050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3162394532826154943820460519381896050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3162394532826154943820460519381896049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3109361409472992580470613600769946986791921 : Int) * 3 ≤ (4 : Int) * 3162394532826154943820460519381896050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3321493902885642033870001275217743239624237 rfl
  have hBridge42 : (q11EdgeS002G020082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3162394532826154943820460519381896050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3162394532826154943820460519381896049999999 rfl
  have hInt45 : (2 : Int) * 3162394532826154943820460519381896050000000 ≤ (3109361409472992580470613600769946986791921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3003295162766667853770919763546048860375763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G020082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G020082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3109361409472992580470613600769946986791921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G020082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G020082P06LogDown_exact : rdn (q11EdgeS002G020082P06LogArgument / pow2z q11EdgeS002G020082P06LogK) = q11EdgeS002G020082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P06LogArgument = N3.frac (3109361409472992580470613600769946986791921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3162394532826154943820460519381896050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3109361409472992580470613600769946986791921 : Int) * 1 * (3162394532826154943820460519381896050000000 : Int) = (3109361409472992580470613600769946986791921 : Int) * 1581197266413077471910230259690948025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P06LogArgument / pow2z q11EdgeS002G020082P06LogK) = N3.frac (3109361409472992580470613600769946986791921) (3162394532826154943820460519381896050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3162394532826154943820460519381896050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1081072898775 : Int) * 3162394532826154943820460519381896050000000 ≤ (3109361409472992580470613600769946986791921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 944520209932501472460584319589092165997696 rfl
  have hInt18 : (3109361409472992580470613600769946986791921 : Int) * 1099511627776 < ((1081072898775 : Int)+1) * 3162394532826154943820460519381896050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217874322893653471359876199792803884002303 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082P06LogArgument / pow2z q11EdgeS002G020082P06LogK)) = N3.frac (1081072898775) 1099511627776 := root129_rdn_cert (1081072898775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P06LogDown = N3.frac (1081072898775) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081072898775 : Int) * 1099511627776 = (1081072898775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082P06LogArgument / pow2z q11EdgeS002G020082P06LogK)) = q11EdgeS002G020082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P06LogUp_exact : rup (q11EdgeS002G020082P06LogArgument / pow2z q11EdgeS002G020082P06LogK) = q11EdgeS002G020082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P06LogArgument = N3.frac (3109361409472992580470613600769946986791921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3162394532826154943820460519381896050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3109361409472992580470613600769946986791921 : Int) * 1 * (3162394532826154943820460519381896050000000 : Int) = (3109361409472992580470613600769946986791921 : Int) * 1581197266413077471910230259690948025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P06LogArgument / pow2z q11EdgeS002G020082P06LogK) = N3.frac (3109361409472992580470613600769946986791921) (3162394532826154943820460519381896050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3162394532826154943820460519381896050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1081072898776 : Int)-1) * 3162394532826154943820460519381896050000000 < (3109361409472992580470613600769946986791921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944520209932501472460584319589092165997695 rfl
  have hInt18 : (3109361409472992580470613600769946986791921 : Int) * 1099511627776 ≤ (1081072898776 : Int) * 3162394532826154943820460519381896050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2217874322893653471359876199792803884002304 rfl
  have hBridge19 : (rup (q11EdgeS002G020082P06LogArgument / pow2z q11EdgeS002G020082P06LogK)) = N3.frac (1081072898776) 1099511627776 := root129_rup_cert (1081072898776 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P06LogUp = N3.frac (135134112347) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081072898776 : Int) * 137438953472 = (135134112347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082P06LogArgument / pow2z q11EdgeS002G020082P06LogK)) = q11EdgeS002G020082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P06LogY_exact : logCoordinate q11EdgeS002G020082P06LogDown = q11EdgeS002G020082P06LogY := by
  have hBridge1 : q11EdgeS002G020082P06LogDown = N3.frac (1081072898775) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1081072898775 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-18438729001 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082P06LogDown - (1 : Rat)) = N3.frac (-18438729001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1081072898775 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2180584526551 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082P06LogDown + (1 : Rat)) = N3.frac (2180584526551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-18438729001 : Int) * 1099511627776 * (2180584526551 : Int) = (-18438729001 : Int) * 1099511627776 * (2180584526551 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082P06LogDown - (1 : Rat)) / (q11EdgeS002G020082P06LogDown + (1 : Rat))) = N3.frac (-18438729001) (2180584526551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082P06LogDown = ((q11EdgeS002G020082P06LogDown - (1 : Rat)) / (q11EdgeS002G020082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082P06LogDown = N3.frac (-18438729001) (2180584526551) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt23 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-18438729001 : Int) * 2180584526551 = (-18438729001 : Int) * 2180584526551 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082P06LogDown = q11EdgeS002G020082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082P06LogH0 : Rat := ((109383577938472346000561156041815323330364924350430457624524896005687107926010368875947892611066491503935543585367340261411804 : Rat) / 109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045)
def q11EdgeS002G020082P06LogH1 : Rat := ((7668197665544695840798101641371900289519614676102671194294986051649063529144665575783546366067779759 : Rat) / 23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045)
def q11EdgeS002G020082P06LogH2 : Rat := ((967614230194095110386495795457676565364511502462076014543750305604037291744 : Rat) / 4837824056914735079562651184375752714461481639993171708007092148368087606045)
def q11EdgeS002G020082P06LogH3 : Rat := ((203497166441635663097478843364449246461204774636749 : Rat) / 1424400946101473577687334246832708479146890414085663)
def q11EdgeS002G020082P06LogH4 : Rat := ((4755227048392244357239420 : Rat) / 42794539896902839415600409)
def q11EdgeS002G020082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P06LogP1 : Rat := ((339986727172318458001 : Rat) / 4754948877433648823955601)
def q11EdgeS002G020082P06LogP2 : Rat := ((115590974653344506104587556421842400916001 : Rat) / 22609538827007517106148162648138229827728419271201)
def q11EdgeS002G020082P06LogP3 : Rat := ((39299397163049016745027243802157488151957449520011922247374001 : Rat) / 107507201264771890656947804097238949210255147555403815733490936630401946801)
def q11EdgeS002G020082P06LogP4 : Rat := ((13361273421310132063215486687208882772048154580877309316916422977688121323857832001 : Rat) / 511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401)
def q11EdgeS002G020082P06LogP5 : Rat := ((4542655621365717885000297984827182138717917652211845565119482763992727027385233209757639069959232290001 : Rat) / 2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001)
def q11EdgeS002G020082P06LogP6 : Rat := ((1544442617379065105629928721513727712146492519444870533253281743630540415059068934455144056345975561175841486873740370748001 : Rat) / 11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601)
theorem q11EdgeS002G020082P06LogH6_exact : hsum (q11EdgeS002G020082P06LogY ^ 2) 6 0 = q11EdgeS002G020082P06LogH6 := by
  have hBridge1 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt2 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge6 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge8 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082P06LogH5_exact : hsum (q11EdgeS002G020082P06LogY ^ 2) 5 1 = q11EdgeS002G020082P06LogH5 := by
  have hBridge1 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt2 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge6 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge8 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (339986727172318458001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4754948877433648823955601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH6)) = q11EdgeS002G020082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 5 0 q11EdgeS002G020082P06LogH6 q11EdgeS002G020082P06LogH5 q11EdgeS002G020082P06LogH6_exact hBridge32
theorem q11EdgeS002G020082P06LogH4_exact : hsum (q11EdgeS002G020082P06LogY ^ 2) 4 2 = q11EdgeS002G020082P06LogH4 := by
  have hBridge1 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt2 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge6 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge8 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P06LogH4 = N3.frac (4755227048392244357239420) (42794539896902839415600409) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (339986727172318458001 : Int) * (1 : Int) * (4754948877433648823955601 : Int) = (30907884288392587091 : Int) * 4754948877433648823955601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH5) = N3.frac (30907884288392587091) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42794539896902839415600409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4754948877433648823955601 + (30907884288392587091 : Int) * 9) * (42794539896902839415600409 : Int) = (4755227048392244357239420 : Int) * 9 * 4754948877433648823955601 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH5)) = N3.frac (4755227048392244357239420) (42794539896902839415600409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42794539896902839415600409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42794539896902839415600409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4755227048392244357239420 : Int) * 42794539896902839415600409 = (4755227048392244357239420 : Int) * 42794539896902839415600409 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH5)) = q11EdgeS002G020082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 4 1 q11EdgeS002G020082P06LogH5 q11EdgeS002G020082P06LogH4 q11EdgeS002G020082P06LogH5_exact hBridge32
theorem q11EdgeS002G020082P06LogH3_exact : hsum (q11EdgeS002G020082P06LogY ^ 2) 3 3 = q11EdgeS002G020082P06LogH3 := by
  have hBridge1 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt2 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge6 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge8 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P06LogH3 = N3.frac (203497166441635663097478843364449246461204774636749) (1424400946101473577687334246832708479146890414085663) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P06LogH4 = N3.frac (4755227048392244357239420) (42794539896902839415600409) := rfl
  have hInt19 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42794539896902839415600409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203485849443067653955333463833244068449555773440809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (339986727172318458001 : Int) * (4755227048392244357239420 : Int) * (203485849443067653955333463833244068449555773440809 : Int) = (1616714081144163163625647315025430235571599420 : Int) * 4754948877433648823955601 * 42794539896902839415600409 := rfl
  have hBridge23 : ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH4) = N3.frac (1616714081144163163625647315025430235571599420) (203485849443067653955333463833244068449555773440809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203485849443067653955333463833244068449555773440809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1424400946101473577687334246832708479146890414085663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 203485849443067653955333463833244068449555773440809 + (1616714081144163163625647315025430235571599420 : Int) * 7) * (1424400946101473577687334246832708479146890414085663 : Int) = (203497166441635663097478843364449246461204774636749 : Int) * 7 * 203485849443067653955333463833244068449555773440809 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH4)) = N3.frac (203497166441635663097478843364449246461204774636749) (1424400946101473577687334246832708479146890414085663) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1424400946101473577687334246832708479146890414085663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1424400946101473577687334246832708479146890414085663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203497166441635663097478843364449246461204774636749 : Int) * 1424400946101473577687334246832708479146890414085663 = (203497166441635663097478843364449246461204774636749 : Int) * 1424400946101473577687334246832708479146890414085663 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH4)) = q11EdgeS002G020082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 3 2 q11EdgeS002G020082P06LogH4 q11EdgeS002G020082P06LogH3 q11EdgeS002G020082P06LogH4_exact hBridge32
theorem q11EdgeS002G020082P06LogH2_exact : hsum (q11EdgeS002G020082P06LogY ^ 2) 2 4 = q11EdgeS002G020082P06LogH2 := by
  have hBridge1 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt2 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge6 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge8 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P06LogH2 = N3.frac (967614230194095110386495795457676565364511502462076014543750305604037291744) (4837824056914735079562651184375752714461481639993171708007092148368087606045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P06LogH3 = N3.frac (203497166441635663097478843364449246461204774636749) (1424400946101473577687334246832708479146890414085663) := rfl
  have hInt19 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1424400946101473577687334246832708479146890414085663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (967564811382947015912530236875150542892296327998634341601418429673617521209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (339986727172318458001 : Int) * (203497166441635663097478843364449246461204774636749 : Int) * (967564811382947015912530236875150542892296327998634341601418429673617521209 : Int) = (9883762229618894793111716505204494443034892688334588466375186083954107 : Int) * 4754948877433648823955601 * 1424400946101473577687334246832708479146890414085663 := rfl
  have hBridge23 : ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH3) = N3.frac (9883762229618894793111716505204494443034892688334588466375186083954107) (967564811382947015912530236875150542892296327998634341601418429673617521209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (967564811382947015912530236875150542892296327998634341601418429673617521209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4837824056914735079562651184375752714461481639993171708007092148368087606045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 967564811382947015912530236875150542892296327998634341601418429673617521209 + (9883762229618894793111716505204494443034892688334588466375186083954107 : Int) * 5) * (4837824056914735079562651184375752714461481639993171708007092148368087606045 : Int) = (967614230194095110386495795457676565364511502462076014543750305604037291744 : Int) * 5 * 967564811382947015912530236875150542892296327998634341601418429673617521209 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH3)) = N3.frac (967614230194095110386495795457676565364511502462076014543750305604037291744) (4837824056914735079562651184375752714461481639993171708007092148368087606045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4837824056914735079562651184375752714461481639993171708007092148368087606045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4837824056914735079562651184375752714461481639993171708007092148368087606045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (967614230194095110386495795457676565364511502462076014543750305604037291744 : Int) * 4837824056914735079562651184375752714461481639993171708007092148368087606045 = (967614230194095110386495795457676565364511502462076014543750305604037291744 : Int) * 4837824056914735079562651184375752714461481639993171708007092148368087606045 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH3)) = q11EdgeS002G020082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 2 3 q11EdgeS002G020082P06LogH3 q11EdgeS002G020082P06LogH2 q11EdgeS002G020082P06LogH3_exact hBridge32
theorem q11EdgeS002G020082P06LogH1_exact : hsum (q11EdgeS002G020082P06LogY ^ 2) 1 5 = q11EdgeS002G020082P06LogH1 := by
  have hBridge1 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt2 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge6 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge8 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P06LogH1 = N3.frac (7668197665544695840798101641371900289519614676102671194294986051649063529144665575783546366067779759) (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P06LogH2 = N3.frac (967614230194095110386495795457676565364511502462076014543750305604037291744) (4837824056914735079562651184375752714461481639993171708007092148368087606045) := rfl
  have hInt19 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4837824056914735079562651184375752714461481639993171708007092148368087606045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (339986727172318458001 : Int) * (967614230194095110386495795457676565364511502462076014543750305604037291744 : Int) * (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 : Int) = (328975995289052763393879534854251757090018553477740172402826718514993099019246896881426248043744 : Int) * 4754948877433648823955601 * 4837824056914735079562651184375752714461481639993171708007092148368087606045 := rfl
  have hBridge23 : ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH2) = N3.frac (328975995289052763393879534854251757090018553477740172402826718514993099019246896881426248043744) (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 + (328975995289052763393879534854251757090018553477740172402826718514993099019246896881426248043744 : Int) * 3) * (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 : Int) = (7668197665544695840798101641371900289519614676102671194294986051649063529144665575783546366067779759 : Int) * 3 * 23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH2)) = N3.frac (7668197665544695840798101641371900289519614676102671194294986051649063529144665575783546366067779759) (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7668197665544695840798101641371900289519614676102671194294986051649063529144665575783546366067779759 : Int) * 23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 = (7668197665544695840798101641371900289519614676102671194294986051649063529144665575783546366067779759 : Int) * 23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH2)) = q11EdgeS002G020082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 1 4 q11EdgeS002G020082P06LogH2 q11EdgeS002G020082P06LogH1 q11EdgeS002G020082P06LogH2_exact hBridge32
theorem q11EdgeS002G020082P06LogH0_exact : hsum (q11EdgeS002G020082P06LogY ^ 2) 0 6 = q11EdgeS002G020082P06LogH0 := by
  have hBridge1 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt2 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge6 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge8 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P06LogH0 = N3.frac (109383577938472346000561156041815323330364924350430457624524896005687107926010368875947892611066491503935543585367340261411804) (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P06LogH1 = N3.frac (7668197665544695840798101641371900289519614676102671194294986051649063529144665575783546366067779759) (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045) := rfl
  have hInt19 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (339986727172318458001 : Int) * (7668197665544695840798101641371900289519614676102671194294986051649063529144665575783546366067779759 : Int) * (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 : Int) = (2607085427618953808496989559894247229213399160090457757335234744768851126634933929158114283925975817567345670920559401759 : Int) * 4754948877433648823955601 * 23003606068648220364104123285511138113287573972647580362367749674791645608136938986659994819459208045 := rfl
  have hBridge23 : ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH1) = N3.frac (2607085427618953808496989559894247229213399160090457757335234744768851126634933929158114283925975817567345670920559401759) (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 + (2607085427618953808496989559894247229213399160090457757335234744768851126634933929158114283925975817567345670920559401759 : Int) * 1) * (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 : Int) = (109383577938472346000561156041815323330364924350430457624524896005687107926010368875947892611066491503935543585367340261411804 : Int) * 1 * 109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH1)) = N3.frac (109383577938472346000561156041815323330364924350430457624524896005687107926010368875947892611066491503935543585367340261411804) (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109383577938472346000561156041815323330364924350430457624524896005687107926010368875947892611066491503935543585367340261411804 : Int) * 109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 = (109383577938472346000561156041815323330364924350430457624524896005687107926010368875947892611066491503935543585367340261411804 : Int) * 109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P06LogY ^ 2) * q11EdgeS002G020082P06LogH1)) = q11EdgeS002G020082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 0 5 q11EdgeS002G020082P06LogH1 q11EdgeS002G020082P06LogH0 q11EdgeS002G020082P06LogH1_exact hBridge32
theorem q11EdgeS002G020082P06LogP0_exact : (q11EdgeS002G020082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P06LogP0 := by
  have hBridge1 : q11EdgeS002G020082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082P06LogP1_exact : (q11EdgeS002G020082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P06LogP1 := by
  have hBridge1 : q11EdgeS002G020082P06LogP1 = N3.frac (339986727172318458001) (4754948877433648823955601) := rfl
  have hBridge2 : q11EdgeS002G020082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt4 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge8 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge10 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (339986727172318458001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 1 * 4754948877433648823955601 := rfl
  have hBridge15 : (q11EdgeS002G020082P06LogP0 * (q11EdgeS002G020082P06LogY ^ 2)) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (339986727172318458001 : Int) * 4754948877433648823955601 = (339986727172318458001 : Int) * 4754948877433648823955601 := rfl
  have hBridge19 : (q11EdgeS002G020082P06LogP0 * (q11EdgeS002G020082P06LogY ^ 2)) = q11EdgeS002G020082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 0 q11EdgeS002G020082P06LogP0 q11EdgeS002G020082P06LogP1 q11EdgeS002G020082P06LogP0_exact hBridge19
theorem q11EdgeS002G020082P06LogP2_exact : (q11EdgeS002G020082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P06LogP2 := by
  have hBridge1 : q11EdgeS002G020082P06LogP2 = N3.frac (115590974653344506104587556421842400916001) (22609538827007517106148162648138229827728419271201) := rfl
  have hBridge2 : q11EdgeS002G020082P06LogP1 = N3.frac (339986727172318458001) (4754948877433648823955601) := rfl
  have hBridge3 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt4 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge8 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge10 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge9.trans hBridge8
  have hInt11 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22609538827007517106148162648138229827728419271201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (339986727172318458001 : Int) * (339986727172318458001 : Int) * (22609538827007517106148162648138229827728419271201 : Int) = (115590974653344506104587556421842400916001 : Int) * 4754948877433648823955601 * 4754948877433648823955601 := rfl
  have hBridge15 : (q11EdgeS002G020082P06LogP1 * (q11EdgeS002G020082P06LogY ^ 2)) = N3.frac (115590974653344506104587556421842400916001) (22609538827007517106148162648138229827728419271201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22609538827007517106148162648138229827728419271201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22609538827007517106148162648138229827728419271201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115590974653344506104587556421842400916001 : Int) * 22609538827007517106148162648138229827728419271201 = (115590974653344506104587556421842400916001 : Int) * 22609538827007517106148162648138229827728419271201 := rfl
  have hBridge19 : (q11EdgeS002G020082P06LogP1 * (q11EdgeS002G020082P06LogY ^ 2)) = q11EdgeS002G020082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 1 q11EdgeS002G020082P06LogP1 q11EdgeS002G020082P06LogP2 q11EdgeS002G020082P06LogP1_exact hBridge19
theorem q11EdgeS002G020082P06LogP3_exact : (q11EdgeS002G020082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P06LogP3 := by
  have hBridge1 : q11EdgeS002G020082P06LogP3 = N3.frac (39299397163049016745027243802157488151957449520011922247374001) (107507201264771890656947804097238949210255147555403815733490936630401946801) := rfl
  have hBridge2 : q11EdgeS002G020082P06LogP2 = N3.frac (115590974653344506104587556421842400916001) (22609538827007517106148162648138229827728419271201) := rfl
  have hBridge3 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt4 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge8 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge10 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge9.trans hBridge8
  have hInt11 : (22609538827007517106148162648138229827728419271201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107507201264771890656947804097238949210255147555403815733490936630401946801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115590974653344506104587556421842400916001 : Int) * (339986727172318458001 : Int) * (107507201264771890656947804097238949210255147555403815733490936630401946801 : Int) = (39299397163049016745027243802157488151957449520011922247374001 : Int) * 22609538827007517106148162648138229827728419271201 * 4754948877433648823955601 := rfl
  have hBridge15 : (q11EdgeS002G020082P06LogP2 * (q11EdgeS002G020082P06LogY ^ 2)) = N3.frac (39299397163049016745027243802157488151957449520011922247374001) (107507201264771890656947804097238949210255147555403815733490936630401946801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107507201264771890656947804097238949210255147555403815733490936630401946801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107507201264771890656947804097238949210255147555403815733490936630401946801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39299397163049016745027243802157488151957449520011922247374001 : Int) * 107507201264771890656947804097238949210255147555403815733490936630401946801 = (39299397163049016745027243802157488151957449520011922247374001 : Int) * 107507201264771890656947804097238949210255147555403815733490936630401946801 := rfl
  have hBridge19 : (q11EdgeS002G020082P06LogP2 * (q11EdgeS002G020082P06LogY ^ 2)) = q11EdgeS002G020082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 2 q11EdgeS002G020082P06LogP2 q11EdgeS002G020082P06LogP3 q11EdgeS002G020082P06LogP2_exact hBridge19
theorem q11EdgeS002G020082P06LogP4_exact : (q11EdgeS002G020082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P06LogP4 := by
  have hBridge1 : q11EdgeS002G020082P06LogP4 = N3.frac (13361273421310132063215486687208882772048154580877309316916422977688121323857832001) (511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401) := rfl
  have hBridge2 : q11EdgeS002G020082P06LogP3 = N3.frac (39299397163049016745027243802157488151957449520011922247374001) (107507201264771890656947804097238949210255147555403815733490936630401946801) := rfl
  have hBridge3 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt4 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge8 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge10 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge9.trans hBridge8
  have hInt11 : (107507201264771890656947804097238949210255147555403815733490936630401946801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39299397163049016745027243802157488151957449520011922247374001 : Int) * (339986727172318458001 : Int) * (511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401 : Int) = (13361273421310132063215486687208882772048154580877309316916422977688121323857832001 : Int) * 107507201264771890656947804097238949210255147555403815733490936630401946801 * 4754948877433648823955601 := rfl
  have hBridge15 : (q11EdgeS002G020082P06LogP3 * (q11EdgeS002G020082P06LogY ^ 2)) = N3.frac (13361273421310132063215486687208882772048154580877309316916422977688121323857832001) (511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13361273421310132063215486687208882772048154580877309316916422977688121323857832001 : Int) * 511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401 = (13361273421310132063215486687208882772048154580877309316916422977688121323857832001 : Int) * 511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401 := rfl
  have hBridge19 : (q11EdgeS002G020082P06LogP3 * (q11EdgeS002G020082P06LogY ^ 2)) = q11EdgeS002G020082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 3 q11EdgeS002G020082P06LogP3 q11EdgeS002G020082P06LogP4 q11EdgeS002G020082P06LogP3_exact hBridge19
theorem q11EdgeS002G020082P06LogP5_exact : (q11EdgeS002G020082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P06LogP5 := by
  have hBridge1 : q11EdgeS002G020082P06LogP5 = N3.frac (4542655621365717885000297984827182138717917652211845565119482763992727027385233209757639069959232290001) (2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001) := rfl
  have hBridge2 : q11EdgeS002G020082P06LogP4 = N3.frac (13361273421310132063215486687208882772048154580877309316916422977688121323857832001) (511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401) := rfl
  have hBridge3 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt4 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge8 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge10 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge9.trans hBridge8
  have hInt11 : (511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13361273421310132063215486687208882772048154580877309316916422977688121323857832001 : Int) * (339986727172318458001 : Int) * (2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001 : Int) = (4542655621365717885000297984827182138717917652211845565119482763992727027385233209757639069959232290001 : Int) * 511191245969960452535647184122469735850834977169946230274838881662036569069709755259110995987982401 * 4754948877433648823955601 := rfl
  have hBridge15 : (q11EdgeS002G020082P06LogP4 * (q11EdgeS002G020082P06LogY ^ 2)) = N3.frac (4542655621365717885000297984827182138717917652211845565119482763992727027385233209757639069959232290001) (2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4542655621365717885000297984827182138717917652211845565119482763992727027385233209757639069959232290001 : Int) * 2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001 = (4542655621365717885000297984827182138717917652211845565119482763992727027385233209757639069959232290001 : Int) * 2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001 := rfl
  have hBridge19 : (q11EdgeS002G020082P06LogP4 * (q11EdgeS002G020082P06LogY ^ 2)) = q11EdgeS002G020082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 4 q11EdgeS002G020082P06LogP4 q11EdgeS002G020082P06LogP5 q11EdgeS002G020082P06LogP4_exact hBridge19
theorem q11EdgeS002G020082P06LogP6_exact : (q11EdgeS002G020082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P06LogP6 := by
  have hBridge1 : q11EdgeS002G020082P06LogP6 = N3.frac (1544442617379065105629928721513727712146492519444870533253281743630540415059068934455144056345975561175841486873740370748001) (11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601) := rfl
  have hBridge2 : q11EdgeS002G020082P06LogP5 = N3.frac (4542655621365717885000297984827182138717917652211845565119482763992727027385233209757639069959232290001) (2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001) := rfl
  have hBridge3 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hInt4 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge8 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge10 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge9.trans hBridge8
  have hInt11 : (2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4542655621365717885000297984827182138717917652211845565119482763992727027385233209757639069959232290001 : Int) * (339986727172318458001 : Int) * (11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601 : Int) = (1544442617379065105629928721513727712146492519444870533253281743630540415059068934455144056345975561175841486873740370748001 : Int) * 2430688241178771712150059090050120646291904687806008159261501350465385312775194087600416322150723678402621694215475993378001 * 4754948877433648823955601 := rfl
  have hBridge15 : (q11EdgeS002G020082P06LogP5 * (q11EdgeS002G020082P06LogY ^ 2)) = N3.frac (1544442617379065105629928721513727712146492519444870533253281743630540415059068934455144056345975561175841486873740370748001) (11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1544442617379065105629928721513727712146492519444870533253281743630540415059068934455144056345975561175841486873740370748001 : Int) * 11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601 = (1544442617379065105629928721513727712146492519444870533253281743630540415059068934455144056345975561175841486873740370748001 : Int) * 11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601 := rfl
  have hBridge19 : (q11EdgeS002G020082P06LogP5 * (q11EdgeS002G020082P06LogY ^ 2)) = q11EdgeS002G020082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06LogY ^ 2) 5 q11EdgeS002G020082P06LogP5 q11EdgeS002G020082P06LogP6 q11EdgeS002G020082P06LogP5_exact hBridge19
def q11EdgeS002G020082P06LogPositive : QI := ⟨((371764148587 : Rat) / 549755813888), ((92941037147 : Rat) / 137438953472)⟩
theorem q11EdgeS002G020082P06LogPositive_exact : logPos q11EdgeS002G020082P06LogArgument q11EdgeS002G020082P06LogK = q11EdgeS002G020082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082P06LogArgument q11EdgeS002G020082P06LogK q11EdgeS002G020082P06LogDown q11EdgeS002G020082P06LogUp q11EdgeS002G020082P06LogY q11EdgeS002G020082P06LogH0 q11EdgeS002G020082P06LogP6 q11EdgeS002G020082P06LogPositive
    q11EdgeS002G020082P06LogDown_exact q11EdgeS002G020082P06LogUp_exact q11EdgeS002G020082P06LogY_exact q11EdgeS002G020082P06LogH0_exact q11EdgeS002G020082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P06LogDown = N3.frac (1081072898775) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082P06LogUp = N3.frac (135134112347) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G020082P06LogY = N3.frac (-18438729001) (2180584526551) := rfl
  have hBridge7 : q11EdgeS002G020082P06LogH0 = N3.frac (109383577938472346000561156041815323330364924350430457624524896005687107926010368875947892611066491503935543585367340261411804) (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045) := rfl
  have hBridge8 : q11EdgeS002G020082P06LogP6 = N3.frac (1544442617379065105629928721513727712146492519444870533253281743630540415059068934455144056345975561175841486873740370748001) (11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1081072898775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081072898774 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2180584526551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2180584526550 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-18438729001 : Int) * 1 < (0 : Int) * 2180584526551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18438729000 rfl
  have hBridge16 : q11EdgeS002G020082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G020082P06LogY) = N3.frac (18438729001) (2180584526551) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-18438729001) (2180584526551))
  have hInt18 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-18438729001 : Int) * (109383577938472346000561156041815323330364924350430457624524896005687107926010368875947892611066491503935543585367340261411804 : Int) * (238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795 : Int) = (-2016894150767253839837053350182306570977791634533453165835028768826571937847144350819648178852505330432936413142212296116328751618527804 : Int) * 2180584526551 * 109380970853044727046752659052255429083135710951270367166767560770942339074883733942018734496782565528117976239696419702010045 := rfl
  have hBridge22 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogH0) = N3.frac (-2016894150767253839837053350182306570977791634533453165835028768826571937847144350819648178852505330432936413142212296116328751618527804) (238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2016894150767253839837053350182306570977791634533453165835028768826571937847144350819648178852505330432936413142212296116328751618527804 : Int) * (238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795 : Int) = (-4033788301534507679674106700364613141955583269066906331670057537653143875694288701639296357705010660865872826284424592232657503237055608 : Int) * 1 * 238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogH0)) = N3.frac (-4033788301534507679674106700364613141955583269066906331670057537653143875694288701639296357705010660865872826284424592232657503237055608) (238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25202756185840847499965132410039509162152440195632113427570356508499425473456502671095509098434860292584510672223572311460565011844699123418715675935406865740151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18438729001 : Int) * (1544442617379065105629928721513727712146492519444870533253281743630540415059068934455144056345975561175841486873740370748001 : Int) * (25202756185840847499965132410039509162152440195632113427570356508499425473456502671095509098434860292584510672223572311460565011844699123418715675935406865740151 : Int) = (28477558879447714373445695090938023785572911578717690722187620964704292580452231489796232845379317669490238084597797399455658101477001 : Int) * 2180584526551 * 11557798323784170806117173325235706391483200855257683212745761297893623133193377675425161665700821457073550768366796086349216057982006002490834133601 := rfl
  have hBridge32 : ((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) = N3.frac (28477558879447714373445695090938023785572911578717690722187620964704292580452231489796232845379317669490238084597797399455658101477001) (25202756185840847499965132410039509162152440195632113427570356508499425473456502671095509098434860292584510672223572311460565011844699123418715675935406865740151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2180584526551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-18438729001 : Int) * (-18438729001 : Int) * (4754948877433648823955601 : Int) = (339986727172318458001 : Int) * 2180584526551 * 2180584526551 := rfl
  have hBridge37 : (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) = N3.frac (339986727172318458001) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G020082P06LogY ^ 2) = (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogY) := pow_two q11EdgeS002G020082P06LogY
  have hBridge39 : (q11EdgeS002G020082P06LogY ^ 2) = N3.frac (339986727172318458001) (4754948877433648823955601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4754948877433648823955601 - (339986727172318458001 : Int) * 1) * (4754948877433648823955601 : Int) = (4754608890706476505497600 : Int) * 1 * 4754948877433648823955601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2)) = N3.frac (4754608890706476505497600) (4754948877433648823955601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25202756185840847499965132410039509162152440195632113427570356508499425473456502671095509098434860292584510672223572311460565011844699123418715675935406865740151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4754948877433648823955601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25200954146994118489898189434939769539637506193613161014553308773630225123904724570254966015279457614394504735234824726842273945767190296047682366243243399577600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4754608890706476505497600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (28477558879447714373445695090938023785572911578717690722187620964704292580452231489796232845379317669490238084597797399455658101477001 : Int) * 4754948877433648823955601 * (25200954146994118489898189434939769539637506193613161014553308773630225123904724570254966015279457614394504735234824726842273945767190296047682366243243399577600 : Int) = (28477558879447714373445695090938023785572911578717690722187620964704292580452231489796232845379317669490238084597797399455658101477001 : Int) * 25202756185840847499965132410039509162152440195632113427570356508499425473456502671095509098434860292584510672223572311460565011844699123418715675935406865740151 * (4754608890706476505497600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) / ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2))) = N3.frac (28477558879447714373445695090938023785572911578717690722187620964704292580452231489796232845379317669490238084597797399455658101477001) (25200954146994118489898189434939769539637506193613161014553308773630225123904724570254966015279457614394504735234824726842273945767190296047682366243243399577600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25200954146994118489898189434939769539637506193613161014553308773630225123904724570254966015279457614394504735234824726842273945767190296047682366243243399577600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (28477558879447714373445695090938023785572911578717690722187620964704292580452231489796232845379317669490238084597797399455658101477001 : Int) * (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 : Int) = (28477558879447714373445695090938023785572911578717690722187620964704292580452231489796232845379317669490238084597797399455658101477001 : Int) * 1 * 25200954146994118489898189434939769539637506193613161014553308773630225123904724570254966015279457614394504735234824726842273945767190296047682366243243399577600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) / ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2)))) = N3.frac (28477558879447714373445695090938023785572911578717690722187620964704292580452231489796232845379317669490238084597797399455658101477001) (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G020082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G020082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G020082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G020082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135134112347 : Int) * 1099511627776 - (1081072898775 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G020082P06LogUp - q11EdgeS002G020082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081072898775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1081072898775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1081072898775 : Int) = (1 : Int) * 1099511627776 * (1081072898775 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G020082P06LogUp - q11EdgeS002G020082P06LogDown) / q11EdgeS002G020082P06LogDown) = N3.frac (1) (1081072898775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4200159024499019748316364905823294923272917698935526835758884795605037520650787428375827669213242935732417455872470787807045657627865049341280394373873899929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4033788301534507679674106700364613141955583269066906331670057537653143875694288701639296357705010660865872826284424592232657503237055608 : Int) * 12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 - (28477558879447714373445695090938023785572911578717690722187620964704292580452231489796232845379317669490238084597797399455658101477001 : Int) * 238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795) * (4200159024499019748316364905823294923272917698935526835758884795605037520650787428375827669213242935732417455872470787807045657627865049341280394373873899929600 : Int) = (-71033650821124990810136965794880920364902412661705977282895724622027834612616313326761121414873303132536547182935490117916145583530532155062343248335103864707 : Int) * 238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795 * 12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) / ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2))))) = N3.frac (-71033650821124990810136965794880920364902412661705977282895724622027834612616313326761121414873303132536547182935490117916145583530532155062343248335103864707) (4200159024499019748316364905823294923272917698935526835758884795605037520650787428375827669213242935732417455872470787807045657627865049341280394373873899929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G020082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4200159024499019748316364905823294923272917698935526835758884795605037520650787428375827669213242935732417455872470787807045657627865049341280394373873899929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (80111675729732890096976564518419168916185716608725105967691131507969618237510441367641976722969874109886502377938667064801133301312733637643440139272192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-71033650821124990810136965794880920364902412661705977282895724622027834612616313326761121414873303132536547182935490117916145583530532155062343248335103864707 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4200159024499019748316364905823294923272917698935526835758884795605037520650787428375827669213242935732417455872470787807045657627865049341280394373873899929600) * (80111675729732890096976564518419168916185716608725105967691131507969618237510441367641976722969874109886502377938667064801133301312733637643440139272192000000000000000000000 : Int) = (54174322794223419286219970949396170539969287904091694374170830859744949407626882432100210217530353668716222525415802267624636365954962689771426410593541679491654308414847689 : Int) * 4200159024499019748316364905823294923272917698935526835758884795605037520650787428375827669213242935732417455872470787807045657627865049341280394373873899929600 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) / ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2))))) + ((q11EdgeS002G020082P06LogK : Rat) * L2.lo)) = N3.frac (54174322794223419286219970949396170539969287904091694374170830859744949407626882432100210217530353668716222525415802267624636365954962689771426410593541679491654308414847689) (80111675729732890096976564518419168916185716608725105967691131507969618237510441367641976722969874109886502377938667064801133301312733637643440139272192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4033788301534507679674106700364613141955583269066906331670057537653143875694288701639296357705010660865872826284424592232657503237055608 : Int) * 12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 + (28477558879447714373445695090938023785572911578717690722187620964704292580452231489796232845379317669490238084597797399455658101477001 : Int) * 238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795) * (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 : Int) = (-213100952463374972430410840429525002199278491093727749972639602720260346402467495605041434836034748493146661956340779595113097770115427269592230833689108640119 : Int) * 238514452541275266724070171481462729195968840283156679420341776764770421009725854313327971047838781884922270496710684647877362479371204795 * 12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) / ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2))))) = N3.frac (-213100952463374972430410840429525002199278491093727749972639602720260346402467495605041434836034748493146661956340779595113097770115427269592230833689108640119) (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1081072898775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-213100952463374972430410840429525002199278491093727749972639602720260346402467495605041434836034748493146661956340779595113097770115427269592230833689108640119 : Int) * 1081072898775 + (1 : Int) * 12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800) * (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 : Int) = (-213100952451719442920999326280961848364361578258717297560323666660477813642605773798137412453654327685210634425802472610887669106519024949462674362351655022967 : Int) * 12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 * 1081072898775 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) / ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2))))) + ((q11EdgeS002G020082P06LogUp - q11EdgeS002G020082P06LogDown) / q11EdgeS002G020082P06LogDown)) = N3.frac (-213100952451719442920999326280961848364361578258717297560323666660477813642605773798137412453654327685210634425802472610887669106519024949462674362351655022967) (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G020082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (240335027189198670290929693555257506748557149826175317903073394523908854712531324102925930168909622329659507133816001194403399903938200912930320417816576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-213100952451719442920999326280961848364361578258717297560323666660477813642605773798137412453654327685210634425802472610887669106519024949462674362351655022967 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800) * (240335027189198670290929693555257506748557149826175317903073394523908854712531324102925930168909622329659507133816001194403399903938200912930320417816576000000000000000000000 : Int) = (162522968382892569441645066965337444496023562611427276555476479172527318596082395582909537672261889710935473494571757666331741815983364629509162432531686510779838130916265893 : Int) * 12600477073497059244949094717469884769818753096806580507276654386815112561952362285127483007639728807197252367617412363421136972883595148023841183121621699788800 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) / ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2))))) + ((q11EdgeS002G020082P06LogUp - q11EdgeS002G020082P06LogDown) / q11EdgeS002G020082P06LogDown)) + ((q11EdgeS002G020082P06LogK : Rat) * L2.hi)) = N3.frac (162522968382892569441645066965337444496023562611427276555476479172527318596082395582909537672261889710935473494571757666331741815983364629509162432531686510779838130916265893) (240335027189198670290929693555257506748557149826175317903073394523908854712531324102925930168909622329659507133816001194403399903938200912930320417816576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (80111675729732890096976564518419168916185716608725105967691131507969618237510441367641976722969874109886502377938667064801133301312733637643440139272192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (743528297174 : Int) * 80111675729732890096976564518419168916185716608725105967691131507969618237510441367641976722969874109886502377938667064801133301312733637643440139272192000000000000000000000 ≤ (54174322794223419286219970949396170539969287904091694374170830859744949407626882432100210217530353668716222525415802267624636365954962689771426410593541679491654308414847689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55092813545599562405263572090691615249138180886379378394593817111606889046673274115450983954087205662327375606012559220784355295870565160647620880384296852292716819501809664 rfl
  have hInt115 : (54174322794223419286219970949396170539969287904091694374170830859744949407626882432100210217530353668716222525415802267624636365954962689771426410593541679491654308414847689 : Int) * 1099511627776 < ((743528297174 : Int)+1) * 80111675729732890096976564518419168916185716608725105967691131507969618237510441367641976722969874109886502377938667064801133301312733637643440139272192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25018862184133327691712992427727553667047535722345727573097314396362729190837167252190992768882668447559126771926107844016778005442168476995819258887895147707283180498190335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) / ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2))))) + ((q11EdgeS002G020082P06LogK : Rat) * L2.lo))) = N3.frac (743528297174) 1099511627776 := root129_rdn_cert (743528297174 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (240335027189198670290929693555257506748557149826175317903073394523908854712531324102925930168909622329659507133816001194403399903938200912930320417816576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((743528297176 : Int)-1) * 240335027189198670290929693555257506748557149826175317903073394523908854712531324102925930168909622329659507133816001194403399903938200912930320417816576000000000000000000000 < (162522968382892569441645066965337444496023562611427276555476479172527318596082395582909537672261889710935473494571757666331741815983364629509162432531686510779838130916265893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169377583929066125513512405556150787713576860672013252857953040094220279885866838541932742596358732961920143903294444303506396704850770413009127397108794485536902368060243967 rfl
  have hInt119 : (162522968382892569441645066965337444496023562611427276555476479172527318596082395582909537672261889710935473494571757666331741815983364629509162432531686510779838130916265893 : Int) * 1099511627776 ≤ (743528297176 : Int) * 240335027189198670290929693555257506748557149826175317903073394523908854712531324102925930168909622329659507133816001194403399903938200912930320417816576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70957443260132544777417287999106719034980289154162065045120354429688574826664485560993187572550889367739363230521556890897003199087430499921193020707781514463097631939756032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) / ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2))))) + ((q11EdgeS002G020082P06LogUp - q11EdgeS002G020082P06LogDown) / q11EdgeS002G020082P06LogDown)) + ((q11EdgeS002G020082P06LogK : Rat) * L2.hi))) = N3.frac (743528297176) 1099511627776 := root129_rup_cert (743528297176 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G020082P06LogPositive.lo = N3.frac (371764148587) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G020082P06LogPositive.hi = N3.frac (92941037147) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (743528297174 : Int) * 549755813888 = (371764148587 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) / ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2))))) + ((q11EdgeS002G020082P06LogK : Rat) * L2.lo))) = q11EdgeS002G020082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (743528297176 : Int) * 137438953472 = (92941037147 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G020082P06LogY * q11EdgeS002G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P06LogY) * q11EdgeS002G020082P06LogP6) / ((1 : Rat) - (q11EdgeS002G020082P06LogY ^ 2))))) + ((q11EdgeS002G020082P06LogUp - q11EdgeS002G020082P06LogDown) / q11EdgeS002G020082P06LogDown)) + ((q11EdgeS002G020082P06LogK : Rat) * L2.hi))) = q11EdgeS002G020082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G020082P06LogValue : QI := ⟨((371764148587 : Rat) / 549755813888), ((92941037147 : Rat) / 137438953472)⟩
theorem q11EdgeS002G020082P06LogValue_exact : logI q11EdgeS002G020082P06LogArgument = q11EdgeS002G020082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082P06LogArgument q11EdgeS002G020082P06LogK q11EdgeS002G020082P06LogPositive q11EdgeS002G020082P06LogValue q11EdgeS002G020082P06LogK_exact q11EdgeS002G020082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P06LogArgument = N3.frac (3109361409472992580470613600769946986791921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (3109361409472992580470613600769946986791921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3109361409472992580470613600769946986791920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P06LogPositive.lo = N3.frac (371764148587) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G020082P06LogPositive.hi = N3.frac (92941037147) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G020082P06LogValue.lo = N3.frac (371764148587) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G020082P06LogValue.hi = N3.frac (92941037147) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (371764148587 : Int) * 549755813888 = (371764148587 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G020082P06LogPositive.lo = q11EdgeS002G020082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (92941037147 : Int) * 137438953472 = (92941037147 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G020082P06LogPositive.hi = q11EdgeS002G020082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082P06AtanMagnitude : Rat := ((1749423342974784403161 : Rat) / 221086807675000000000)
def q11EdgeS002G020082P06AtanReduced : Rat := ((221086807675000000000 : Rat) / 1749423342974784403161)
def q11EdgeS002G020082P06AtanRatio : Rat := ((-865076112274784403161 : Rat) / 7218780179574137612644)
def q11EdgeS002G020082P06AtanDown : Rat := ((-131762045761 : Rat) / 1099511627776)
def q11EdgeS002G020082P06AtanUp : Rat := ((-2058781965 : Rat) / 17179869184)
def q11EdgeS002G020082P06AtanIndex : Nat := 1
theorem q11EdgeS002G020082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082P06AtanArgument = q11EdgeS002G020082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082P06AtanArgument = N3.frac (1749423342974784403161) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (1749423342974784403161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1749423342974784403161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082P06AtanMagnitude = N3.frac (1749423342974784403161) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1749423342974784403161 : Int) * 221086807675000000000 = (1749423342974784403161 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082P06AtanArgument = q11EdgeS002G020082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082P06AtanMagnitude = q11EdgeS002G020082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G020082P06AtanMagnitude = N3.frac (1749423342974784403161) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (1749423342974784403161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1528336535299784403160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1749423342974784403161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1749423342974784403161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (1749423342974784403161 : Int) = (221086807675000000000 : Int) * 1 * (1749423342974784403161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082P06AtanMagnitude) = N3.frac (221086807675000000000) (1749423342974784403161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082P06AtanReduced = N3.frac (221086807675000000000) (1749423342974784403161) := rfl
  have hInt14 : (1749423342974784403161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1749423342974784403161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 1749423342974784403161 = (221086807675000000000 : Int) * 1749423342974784403161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082P06AtanMagnitude) = q11EdgeS002G020082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082P06AtanIndex_exact : atIdx q11EdgeS002G020082P06AtanReduced = q11EdgeS002G020082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G020082P06AtanReduced = N3.frac (221086807675000000000) (1749423342974784403161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1749423342974784403161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1749423342974784403160 rfl
  have hInt12 : (1 : Int) * 1749423342974784403161 ≤ (221086807675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19271118425215596839 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G020082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1749423342974784403161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1749423342974784403160 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (221086807675000000000 : Int) * 8 < (3 : Int) * 1749423342974784403161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3479575567524353209482 rfl
  have hBridge25 : q11EdgeS002G020082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G020082P06AtanIndex]
theorem q11EdgeS002G020082P06AtanRatio_exact : (q11EdgeS002G020082P06AtanReduced - (q11EdgeS002G020082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082P06AtanReduced * ((q11EdgeS002G020082P06AtanIndex : Rat) / 4)) = q11EdgeS002G020082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G020082P06AtanReduced = N3.frac (221086807675000000000) (1749423342974784403161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G020082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G020082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G020082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1749423342974784403161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6997693371899137612644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 4 - (1 : Int) * 1749423342974784403161) * (6997693371899137612644 : Int) = (-865076112274784403161 : Int) * 1749423342974784403161 * 4 := rfl
  have hBridge16 : (q11EdgeS002G020082P06AtanReduced - ((q11EdgeS002G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-865076112274784403161) (6997693371899137612644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1749423342974784403161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1749423342974784403161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (1 : Int) * (1749423342974784403161 : Int) = (55271701918750000000 : Int) * 1749423342974784403161 * 4 := rfl
  have hBridge22 : (q11EdgeS002G020082P06AtanReduced * ((q11EdgeS002G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (55271701918750000000) (1749423342974784403161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1749423342974784403161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1749423342974784403161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1749423342974784403161 + (55271701918750000000 : Int) * 1) * (1749423342974784403161 : Int) = (1804695044893534403161 : Int) * 1 * 1749423342974784403161 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082P06AtanReduced * ((q11EdgeS002G020082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1804695044893534403161) (1749423342974784403161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6997693371899137612644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1749423342974784403161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7218780179574137612644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1804695044893534403161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-865076112274784403161 : Int) * 1749423342974784403161 * (7218780179574137612644 : Int) = (-865076112274784403161 : Int) * 6997693371899137612644 * (1804695044893534403161 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P06AtanReduced - ((q11EdgeS002G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P06AtanReduced * ((q11EdgeS002G020082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-865076112274784403161) (7218780179574137612644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082P06AtanRatio = N3.frac (-865076112274784403161) (7218780179574137612644) := rfl
  have hInt35 : (7218780179574137612644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7218780179574137612644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-865076112274784403161 : Int) * 7218780179574137612644 = (-865076112274784403161 : Int) * 7218780179574137612644 := rfl
  have hBridge38 : ((q11EdgeS002G020082P06AtanReduced - ((q11EdgeS002G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P06AtanReduced * ((q11EdgeS002G020082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082P06AtanDown_exact : rdn q11EdgeS002G020082P06AtanRatio = q11EdgeS002G020082P06AtanDown := by
  have hBridge1 : q11EdgeS002G020082P06AtanRatio = N3.frac (-865076112274784403161) (7218780179574137612644) := rfl
  have hInt2 : 0 < (7218780179574137612644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-131762045761 : Int) * 7218780179574137612644 ≤ (-865076112274784403161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2265384290302270402148 rfl
  have hInt4 : (-865076112274784403161 : Int) * 1099511627776 < ((-131762045761 : Int)+1) * 7218780179574137612644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4953395889271867210495 rfl
  have hBridge5 : (rdn q11EdgeS002G020082P06AtanRatio) = N3.frac (-131762045761) 1099511627776 := root129_rdn_cert (-131762045761 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131762045761 : Int) * 1099511627776 = (-131762045761 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082P06AtanRatio) = q11EdgeS002G020082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082P06AtanUp_exact : rup q11EdgeS002G020082P06AtanRatio = q11EdgeS002G020082P06AtanUp := by
  have hBridge1 : q11EdgeS002G020082P06AtanRatio = N3.frac (-865076112274784403161) (7218780179574137612644) := rfl
  have hInt2 : 0 < (7218780179574137612644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-131762045760 : Int)-1) * 7218780179574137612644 < (-865076112274784403161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2265384290302270402147 rfl
  have hInt4 : (-865076112274784403161 : Int) * 1099511627776 ≤ (-131762045760 : Int) * 7218780179574137612644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4953395889271867210496 rfl
  have hBridge5 : (rup q11EdgeS002G020082P06AtanRatio) = N3.frac (-131762045760) 1099511627776 := root129_rup_cert (-131762045760 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P06AtanUp = N3.frac (-2058781965) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131762045760 : Int) * 17179869184 = (-2058781965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082P06AtanRatio) = q11EdgeS002G020082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082P06AtanH0 : Rat := ((8905029840823536294787478806556278131675327147844874772091867333438839246921803282391794717661519630391642720245541274063173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G020082P06AtanH1 : Rat := ((2446023141886023548152175650872303358486797159997500075657971985772925933638364282546320252876570427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G020082P06AtanH2 : Rat := ((1212003785354845672335570922417421695037342788754403946280632505714547994693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G020082P06AtanH3 : Rat := ((143091540642835423657968568439217558233675119121215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G020082P06AtanH4 : Rat := ((13141932885432806199145847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G020082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P06AtanP1 : Rat := ((17361236703123858069121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G020082P06AtanP2 : Rat := ((301412539861894968720187773117412382413712641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G020082P06AtanP3 : Rat := ((5232894449832113857272111658527643732058495161933921528107209458561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G020082P06AtanP4 : Rat := ((90849519185998423489417691609323882435429390794769690391878786711540883457799873323194881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G020082P06AtanP5 : Rat := ((1577260006953110959611564768057278251211821666189849380567805950421345351914172359399135131435566658543451369601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G020082P06AtanP6 : Rat := ((27383184323083741571002836232299253009575339241071551041898875399923805581925382563539569500085854685044602273364177470420942776190721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G020082P06AtanH6_exact : hsum (-q11EdgeS002G020082P06AtanDown ^ 2) 6 0 = q11EdgeS002G020082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge8 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (-17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082P06AtanH5_exact : hsum (-q11EdgeS002G020082P06AtanDown ^ 2) 5 1 = q11EdgeS002G020082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge8 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (-17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17361236703123858069121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH6)) = q11EdgeS002G020082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P06AtanDown ^ 2) 5 0 q11EdgeS002G020082P06AtanH6 q11EdgeS002G020082P06AtanH5 q11EdgeS002G020082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_472c4255111aab6c : q11EdgeS002G020082P06AtanH4 = N3.frac (13141932885432806199145847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanH4_exact : hsum (-q11EdgeS002G020082P06AtanDown ^ 2) 4 2 = q11EdgeS002G020082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge8 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (-17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P06AtanH4 = N3.frac (13141932885432806199145847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_472c4255111aab6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17361236703123858069121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17361236703123858069121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH5) = N3.frac (-17361236703123858069121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17361236703123858069121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13141932885432806199145847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH5)) = N3.frac (13141932885432806199145847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13141932885432806199145847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13141932885432806199145847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH5)) = q11EdgeS002G020082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P06AtanDown ^ 2) 4 1 q11EdgeS002G020082P06AtanH5 q11EdgeS002G020082P06AtanH4 q11EdgeS002G020082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e49bf3dde9a4157b : q11EdgeS002G020082P06AtanH3 = N3.frac (143091540642835423657968568439217558233675119121215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanH3_exact : hsum (-q11EdgeS002G020082P06AtanDown ^ 2) 3 3 = q11EdgeS002G020082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge8 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (-17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P06AtanH3 = N3.frac (143091540642835423657968568439217558233675119121215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e49bf3dde9a4157b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P06AtanH4 = N3.frac (13141932885432806199145847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_472c4255111aab6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17361236703123858069121 : Int) * (13141932885432806199145847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-228160207560566463456604285670637244608886090487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH4) = N3.frac (-228160207560566463456604285670637244608886090487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-228160207560566463456604285670637244608886090487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143091540642835423657968568439217558233675119121215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH4)) = N3.frac (143091540642835423657968568439217558233675119121215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143091540642835423657968568439217558233675119121215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143091540642835423657968568439217558233675119121215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH4)) = q11EdgeS002G020082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P06AtanDown ^ 2) 3 2 q11EdgeS002G020082P06AtanH4 q11EdgeS002G020082P06AtanH3 q11EdgeS002G020082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_28377f5c804b4a40 : q11EdgeS002G020082P06AtanH2 = N3.frac (1212003785354845672335570922417421695037342788754403946280632505714547994693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanH2_exact : hsum (-q11EdgeS002G020082P06AtanDown ^ 2) 2 4 = q11EdgeS002G020082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge8 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (-17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P06AtanH2 = N3.frac (1212003785354845672335570922417421695037342788754403946280632505714547994693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28377f5c804b4a40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P06AtanH3 = N3.frac (143091540642835423657968568439217558233675119121215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e49bf3dde9a4157b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17361236703123858069121 : Int) * (143091540642835423657968568439217558233675119121215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2484246107314933613130849119484167286220710356079998339528118356247502015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH3) = N3.frac (-2484246107314933613130849119484167286220710356079998339528118356247502015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2484246107314933613130849119484167286220710356079998339528118356247502015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212003785354845672335570922417421695037342788754403946280632505714547994693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH3)) = N3.frac (1212003785354845672335570922417421695037342788754403946280632505714547994693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212003785354845672335570922417421695037342788754403946280632505714547994693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212003785354845672335570922417421695037342788754403946280632505714547994693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH3)) = q11EdgeS002G020082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P06AtanDown ^ 2) 2 3 q11EdgeS002G020082P06AtanH3 q11EdgeS002G020082P06AtanH2 q11EdgeS002G020082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d958500e0cefe89a : q11EdgeS002G020082P06AtanH1 = N3.frac (2446023141886023548152175650872303358486797159997500075657971985772925933638364282546320252876570427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanH1_exact : hsum (-q11EdgeS002G020082P06AtanDown ^ 2) 1 5 = q11EdgeS002G020082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge8 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (-17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P06AtanH1 = N3.frac (2446023141886023548152175650872303358486797159997500075657971985772925933638364282546320252876570427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d958500e0cefe89a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P06AtanH2 = N3.frac (1212003785354845672335570922417421695037342788754403946280632505714547994693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28377f5c804b4a40
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17361236703123858069121 : Int) * (1212003785354845672335570922417421695037342788754403946280632505714547994693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-21041884602627597014074419753529333879326563324433873630861071261737849638275552730200957535174853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH2) = N3.frac (-21041884602627597014074419753529333879326563324433873630861071261737849638275552730200957535174853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-21041884602627597014074419753529333879326563324433873630861071261737849638275552730200957535174853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446023141886023548152175650872303358486797159997500075657971985772925933638364282546320252876570427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH2)) = N3.frac (2446023141886023548152175650872303358486797159997500075657971985772925933638364282546320252876570427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446023141886023548152175650872303358486797159997500075657971985772925933638364282546320252876570427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446023141886023548152175650872303358486797159997500075657971985772925933638364282546320252876570427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH2)) = q11EdgeS002G020082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P06AtanDown ^ 2) 1 4 q11EdgeS002G020082P06AtanH2 q11EdgeS002G020082P06AtanH1 q11EdgeS002G020082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_14837560be350d69 : q11EdgeS002G020082P06AtanH0 = N3.frac (8905029840823536294787478806556278131675327147844874772091867333438839246921803282391794717661519630391642720245541274063173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanH0_exact : hsum (-q11EdgeS002G020082P06AtanDown ^ 2) 0 6 = q11EdgeS002G020082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge8 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (-17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P06AtanH0 = N3.frac (8905029840823536294787478806556278131675327147844874772091867333438839246921803282391794717661519630391642720245541274063173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14837560be350d69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P06AtanH1 = N3.frac (2446023141886023548152175650872303358486797159997500075657971985772925933638364282546320252876570427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d958500e0cefe89a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17361236703123858069121 : Int) * (2446023141886023548152175650872303358486797159997500075657971985772925933638364282546320252876570427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-42465986747601968370281124434158012877103424308384699866367336974504763366551456999926431454157955533761770640028790484667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH1) = N3.frac (-42465986747601968370281124434158012877103424308384699866367336974504763366551456999926431454157955533761770640028790484667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-42465986747601968370281124434158012877103424308384699866367336974504763366551456999926431454157955533761770640028790484667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8905029840823536294787478806556278131675327147844874772091867333438839246921803282391794717661519630391642720245541274063173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH1)) = N3.frac (8905029840823536294787478806556278131675327147844874772091867333438839246921803282391794717661519630391642720245541274063173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8905029840823536294787478806556278131675327147844874772091867333438839246921803282391794717661519630391642720245541274063173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8905029840823536294787478806556278131675327147844874772091867333438839246921803282391794717661519630391642720245541274063173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P06AtanDown ^ 2)) * q11EdgeS002G020082P06AtanH1)) = q11EdgeS002G020082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P06AtanDown ^ 2) 0 5 q11EdgeS002G020082P06AtanH1 q11EdgeS002G020082P06AtanH0 q11EdgeS002G020082P06AtanH1_exact hBridge33
theorem q11EdgeS002G020082P06AtanP0_exact : (q11EdgeS002G020082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G020082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fc9ded9217832720 : q11EdgeS002G020082P06AtanP1 = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanP1_exact : (q11EdgeS002G020082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G020082P06AtanP1 = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc9ded9217832720
  have hBridge2 : q11EdgeS002G020082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge10 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17361236703123858069121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P06AtanP0 * (q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17361236703123858069121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17361236703123858069121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P06AtanP0 * (q11EdgeS002G020082P06AtanDown ^ 2)) = q11EdgeS002G020082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06AtanDown ^ 2) 0 q11EdgeS002G020082P06AtanP0 q11EdgeS002G020082P06AtanP1 q11EdgeS002G020082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a0e4c713c3a8cc72 : q11EdgeS002G020082P06AtanP2 = N3.frac (301412539861894968720187773117412382413712641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanP2_exact : (q11EdgeS002G020082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G020082P06AtanP2 = N3.frac (301412539861894968720187773117412382413712641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a0e4c713c3a8cc72
  have hBridge2 : q11EdgeS002G020082P06AtanP1 = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc9ded9217832720
  have hBridge3 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge10 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17361236703123858069121 : Int) * (17361236703123858069121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (301412539861894968720187773117412382413712641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P06AtanP1 * (q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (301412539861894968720187773117412382413712641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301412539861894968720187773117412382413712641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (301412539861894968720187773117412382413712641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P06AtanP1 * (q11EdgeS002G020082P06AtanDown ^ 2)) = q11EdgeS002G020082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06AtanDown ^ 2) 1 q11EdgeS002G020082P06AtanP1 q11EdgeS002G020082P06AtanP2 q11EdgeS002G020082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a1a99fe990b0e55c : q11EdgeS002G020082P06AtanP3 = N3.frac (5232894449832113857272111658527643732058495161933921528107209458561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanP3_exact : (q11EdgeS002G020082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G020082P06AtanP3 = N3.frac (5232894449832113857272111658527643732058495161933921528107209458561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1a99fe990b0e55c
  have hBridge2 : q11EdgeS002G020082P06AtanP2 = N3.frac (301412539861894968720187773117412382413712641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a0e4c713c3a8cc72
  have hBridge3 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge10 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301412539861894968720187773117412382413712641 : Int) * (17361236703123858069121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5232894449832113857272111658527643732058495161933921528107209458561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P06AtanP2 * (q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (5232894449832113857272111658527643732058495161933921528107209458561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5232894449832113857272111658527643732058495161933921528107209458561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5232894449832113857272111658527643732058495161933921528107209458561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P06AtanP2 * (q11EdgeS002G020082P06AtanDown ^ 2)) = q11EdgeS002G020082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06AtanDown ^ 2) 2 q11EdgeS002G020082P06AtanP2 q11EdgeS002G020082P06AtanP3 q11EdgeS002G020082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27c49c47ce07f29b : q11EdgeS002G020082P06AtanP4 = N3.frac (90849519185998423489417691609323882435429390794769690391878786711540883457799873323194881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanP4_exact : (q11EdgeS002G020082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G020082P06AtanP4 = N3.frac (90849519185998423489417691609323882435429390794769690391878786711540883457799873323194881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27c49c47ce07f29b
  have hBridge2 : q11EdgeS002G020082P06AtanP3 = N3.frac (5232894449832113857272111658527643732058495161933921528107209458561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1a99fe990b0e55c
  have hBridge3 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge10 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5232894449832113857272111658527643732058495161933921528107209458561 : Int) * (17361236703123858069121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (90849519185998423489417691609323882435429390794769690391878786711540883457799873323194881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P06AtanP3 * (q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (90849519185998423489417691609323882435429390794769690391878786711540883457799873323194881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90849519185998423489417691609323882435429390794769690391878786711540883457799873323194881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (90849519185998423489417691609323882435429390794769690391878786711540883457799873323194881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P06AtanP3 * (q11EdgeS002G020082P06AtanDown ^ 2)) = q11EdgeS002G020082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06AtanDown ^ 2) 3 q11EdgeS002G020082P06AtanP3 q11EdgeS002G020082P06AtanP4 q11EdgeS002G020082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9904821fee960247 : q11EdgeS002G020082P06AtanP5 = N3.frac (1577260006953110959611564768057278251211821666189849380567805950421345351914172359399135131435566658543451369601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanP5_exact : (q11EdgeS002G020082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G020082P06AtanP5 = N3.frac (1577260006953110959611564768057278251211821666189849380567805950421345351914172359399135131435566658543451369601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9904821fee960247
  have hBridge2 : q11EdgeS002G020082P06AtanP4 = N3.frac (90849519185998423489417691609323882435429390794769690391878786711540883457799873323194881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27c49c47ce07f29b
  have hBridge3 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge10 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90849519185998423489417691609323882435429390794769690391878786711540883457799873323194881 : Int) * (17361236703123858069121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1577260006953110959611564768057278251211821666189849380567805950421345351914172359399135131435566658543451369601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P06AtanP4 * (q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (1577260006953110959611564768057278251211821666189849380567805950421345351914172359399135131435566658543451369601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1577260006953110959611564768057278251211821666189849380567805950421345351914172359399135131435566658543451369601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1577260006953110959611564768057278251211821666189849380567805950421345351914172359399135131435566658543451369601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P06AtanP4 * (q11EdgeS002G020082P06AtanDown ^ 2)) = q11EdgeS002G020082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06AtanDown ^ 2) 4 q11EdgeS002G020082P06AtanP4 q11EdgeS002G020082P06AtanP5 q11EdgeS002G020082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9549d9fde0c90f52 : q11EdgeS002G020082P06AtanP6 = N3.frac (27383184323083741571002836232299253009575339241071551041898875399923805581925382563539569500085854685044602273364177470420942776190721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanP6_exact : (q11EdgeS002G020082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G020082P06AtanP6 = N3.frac (27383184323083741571002836232299253009575339241071551041898875399923805581925382563539569500085854685044602273364177470420942776190721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9549d9fde0c90f52
  have hBridge2 : q11EdgeS002G020082P06AtanP5 = N3.frac (1577260006953110959611564768057278251211821666189849380567805950421345351914172359399135131435566658543451369601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9904821fee960247
  have hBridge3 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131762045761 : Int) * (-131762045761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17361236703123858069121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P06AtanDown ^ 2) = (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanDown) := pow_two q11EdgeS002G020082P06AtanDown
  have hBridge10 : (q11EdgeS002G020082P06AtanDown ^ 2) = N3.frac (17361236703123858069121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1577260006953110959611564768057278251211821666189849380567805950421345351914172359399135131435566658543451369601 : Int) * (17361236703123858069121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27383184323083741571002836232299253009575339241071551041898875399923805581925382563539569500085854685044602273364177470420942776190721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P06AtanP5 * (q11EdgeS002G020082P06AtanDown ^ 2)) = N3.frac (27383184323083741571002836232299253009575339241071551041898875399923805581925382563539569500085854685044602273364177470420942776190721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27383184323083741571002836232299253009575339241071551041898875399923805581925382563539569500085854685044602273364177470420942776190721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27383184323083741571002836232299253009575339241071551041898875399923805581925382563539569500085854685044602273364177470420942776190721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P06AtanP5 * (q11EdgeS002G020082P06AtanDown ^ 2)) = q11EdgeS002G020082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P06AtanDown ^ 2) 5 q11EdgeS002G020082P06AtanP5 q11EdgeS002G020082P06AtanP6 q11EdgeS002G020082P06AtanP5_exact hBridge19
def q11EdgeS002G020082P06AtanSeries : QI := ⟨((-18440331060223066872909396234580512601417358683299980535806008582866869448150713863114850670713213839355267735089600247558456235580504381159202424013029435574729 : Rat) / (45045 * 2 ^ 520)), ((-18440331060057443823266402164202919488194899556258569017525268918153347289842349153446011816276550642473803191959119116575503920446078121756685098361065099687479 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G020082P06AtanShifted : QI := ⟨((1853600434596182715111750519401073294263908888716269351876953771571323118164169067898120013100308481056448024165981156290131301336482007139294516475912909687514375849165003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1853600434611977760006180573205296967877821361301569118012421432266253895759168220671772246904325606543711249925876133040686781099613674720166049450290691756509603386737223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G020082P06AtanPositive : QI := ⟨((21307772543848519169966788054660101489051611452630357439875360894406363258425533431936833700795561744942965576071976961369542434360118420686937722528324252386975316345408789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21307772543864314214934943048430666017932895990162456807916627875583298962741670014548431108029103153092587252486282114499528759466513059967114351163256738221014135645612729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G020082P06AtanValue : QI := ⟨((198611077919 : Rat) / 137438953472), ((794444311677 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_200e0c487a25ab30 : q11EdgeS002G020082P06AtanSeries.lo = N3.frac (-18440331060223066872909396234580512601417358683299980535806008582866869448150713863114850670713213839355267735089600247558456235580504381159202424013029435574729) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df2659093ee4c66d : q11EdgeS002G020082P06AtanSeries.hi = N3.frac (-18440331060057443823266402164202919488194899556258569017525268918153347289842349153446011816276550642473803191959119116575503920446078121756685098361065099687479) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanSeries_exact : atser q11EdgeS002G020082P06AtanRatio = q11EdgeS002G020082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082P06AtanRatio q11EdgeS002G020082P06AtanDown q11EdgeS002G020082P06AtanUp q11EdgeS002G020082P06AtanH0 q11EdgeS002G020082P06AtanP6 q11EdgeS002G020082P06AtanSeries
    q11EdgeS002G020082P06AtanDown_exact q11EdgeS002G020082P06AtanUp_exact q11EdgeS002G020082P06AtanH0_exact q11EdgeS002G020082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P06AtanDown = N3.frac (-131762045761) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082P06AtanUp = N3.frac (-2058781965) (17179869184) := rfl
  have hBridge6 : q11EdgeS002G020082P06AtanH0 = N3.frac (8905029840823536294787478806556278131675327147844874772091867333438839246921803282391794717661519630391642720245541274063173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14837560be350d69
  have hBridge7 : q11EdgeS002G020082P06AtanP6 = N3.frac (27383184323083741571002836232299253009575339241071551041898875399923805581925382563539569500085854685044602273364177470420942776190721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9549d9fde0c90f52
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-131762045761 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131762045760 rfl
  have hBridge11 : q11EdgeS002G020082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-131762045761 : Int) * (8905029840823536294787478806556278131675327147844874772091867333438839246921803282391794717661519630391642720245541274063173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1173344949389661335199632168279285986007648039248982002249683069284509382347633422483147661119435224448463434456955530509326043230859653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanH0) = N3.frac (-1173344949389661335199632168279285986007648039248982002249683069284509382347633422483147661119435224448463434456955530509326043230859653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G020082P06AtanDown) = N3.frac (131762045761) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-131762045761) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (131762045761 : Int) * (27383184323083741571002836232299253009575339241071551041898875399923805581925382563539569500085854685044602273364177470420942776190721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3608064385860057765513573738301003001293782820259168719057926848779197646998919491824532246604552278439643127069055383275729486009204161665583681 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G020082P06AtanDown) * q11EdgeS002G020082P06AtanP6) = N3.frac (3608064385860057765513573738301003001293782820259168719057926848779197646998919491824532246604552278439643127069055383275729486009204161665583681) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3608064385860057765513573738301003001293782820259168719057926848779197646998919491824532246604552278439643127069055383275729486009204161665583681 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3608064385860057765513573738301003001293782820259168719057926848779197646998919491824532246604552278439643127069055383275729486009204161665583681 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G020082P06AtanDown) * q11EdgeS002G020082P06AtanP6) / (13 : Rat)) = N3.frac (3608064385860057765513573738301003001293782820259168719057926848779197646998919491824532246604552278439643127069055383275729486009204161665583681) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1173344949389661335199632168279285986007648039248982002249683069284509382347633422483147661119435224448463434456955530509326043230859653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3608064385860057765513573738301003001293782820259168719057926848779197646998919491824532246604552278439643127069055383275729486009204161665583681 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18440331060223066872909396234580512601417358683299980535806008582866869448150713863114850670713213839355267735089600247558456235580504381159202424013029435574729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanH0) - (((-q11EdgeS002G020082P06AtanDown) * q11EdgeS002G020082P06AtanP6) / (13 : Rat))) = N3.frac (-18440331060223066872909396234580512601417358683299980535806008582866869448150713863114850670713213839355267735089600247558456235580504381159202424013029435574729) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1173344949389661335199632168279285986007648039248982002249683069284509382347633422483147661119435224448463434456955530509326043230859653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3608064385860057765513573738301003001293782820259168719057926848779197646998919491824532246604552278439643127069055383275729486009204161665583681 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18440331060198062986715386034265503535410932732501014620861612543643798015088674023421148158634869830886298187800013520687867681774403575821158639172686940665399 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanH0) + (((-q11EdgeS002G020082P06AtanDown) * q11EdgeS002G020082P06AtanP6) / (13 : Rat))) = N3.frac (-18440331060198062986715386034265503535410932732501014620861612543643798015088674023421148158634869830886298187800013520687867681774403575821158639172686940665399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2058781965 : Int) * 1099511627776 - (-131762045761 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G020082P06AtanUp - q11EdgeS002G020082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-18440331060198062986715386034265503535410932732501014620861612543643798015088674023421148158634869830886298187800013520687867681774403575821158639172686940665399 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18440331060057443823266402164202919488194899556258569017525268918153347289842349153446011816276550642473803191959119116575503920446078121756685098361065099687479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanH0) + (((-q11EdgeS002G020082P06AtanDown) * q11EdgeS002G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P06AtanUp - q11EdgeS002G020082P06AtanDown)) = N3.frac (-18440331060057443823266402164202919488194899556258569017525268918153347289842349153446011816276550642473803191959119116575503920446078121756685098361065099687479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G020082P06AtanSeries.lo = N3.frac (-18440331060223066872909396234580512601417358683299980535806008582866869448150713863114850670713213839355267735089600247558456235580504381159202424013029435574729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_200e0c487a25ab30
  have hBridge53 : q11EdgeS002G020082P06AtanSeries.hi = N3.frac (-18440331060057443823266402164202919488194899556258569017525268918153347289842349153446011816276550642473803191959119116575503920446078121756685098361065099687479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df2659093ee4c66d
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-18440331060223066872909396234580512601417358683299980535806008582866869448150713863114850670713213839355267735089600247558456235580504381159202424013029435574729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18440331060223066872909396234580512601417358683299980535806008582866869448150713863114850670713213839355267735089600247558456235580504381159202424013029435574729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanH0) - (((-q11EdgeS002G020082P06AtanDown) * q11EdgeS002G020082P06AtanP6) / (13 : Rat))) = q11EdgeS002G020082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-18440331060057443823266402164202919488194899556258569017525268918153347289842349153446011816276550642473803191959119116575503920446078121756685098361065099687479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18440331060057443823266402164202919488194899556258569017525268918153347289842349153446011816276550642473803191959119116575503920446078121756685098361065099687479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G020082P06AtanDown * q11EdgeS002G020082P06AtanH0) + (((-q11EdgeS002G020082P06AtanDown) * q11EdgeS002G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P06AtanUp - q11EdgeS002G020082P06AtanDown)) = q11EdgeS002G020082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_41df752b02025a5e : q11EdgeS002G020082P06AtanShifted.lo = N3.frac (1853600434596182715111750519401073294263908888716269351876953771571323118164169067898120013100308481056448024165981156290131301336482007139294516475912909687514375849165003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9564817a2b026939 : q11EdgeS002G020082P06AtanShifted.hi = N3.frac (1853600434611977760006180573205296967877821361301569118012421432266253895759168220671772246904325606543711249925876133040686781099613674720166049450290691756509603386737223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanShifted_exact : atanS q11EdgeS002G020082P06AtanReduced = q11EdgeS002G020082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082P06AtanReduced q11EdgeS002G020082P06AtanRatio q11EdgeS002G020082P06AtanIndex q11EdgeS002G020082P06AtanSeries q11EdgeS002G020082P06AtanShifted
    q11EdgeS002G020082P06AtanIndex_exact q11EdgeS002G020082P06AtanRatio_exact q11EdgeS002G020082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G020082P06AtanSeries.lo = N3.frac (-18440331060223066872909396234580512601417358683299980535806008582866869448150713863114850670713213839355267735089600247558456235580504381159202424013029435574729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_200e0c487a25ab30
  have hBridge9 : q11EdgeS002G020082P06AtanSeries.hi = N3.frac (-18440331060057443823266402164202919488194899556258569017525268918153347289842349153446011816276550642473803191959119116575503920446078121756685098361065099687479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df2659093ee4c66d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18440331060223066872909396234580512601417358683299980535806008582866869448150713863114850670713213839355267735089600247558456235580504381159202424013029435574729 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1853600434596182715111750519401073294263908888716269351876953771571323118164169067898120013100308481056448024165981156290131301336482007139294516475912909687514375849165003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G020082P06AtanSeries.lo) = N3.frac (1853600434596182715111750519401073294263908888716269351876953771571323118164169067898120013100308481056448024165981156290131301336482007139294516475912909687514375849165003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18440331060057443823266402164202919488194899556258569017525268918153347289842349153446011816276550642473803191959119116575503920446078121756685098361065099687479 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1853600434611977760006180573205296967877821361301569118012421432266253895759168220671772246904325606543711249925876133040686781099613674720166049450290691756509603386737223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G020082P06AtanSeries.hi) = N3.frac (1853600434611977760006180573205296967877821361301569118012421432266253895759168220671772246904325606543711249925876133040686781099613674720166049450290691756509603386737223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G020082P06AtanShifted.lo = N3.frac (1853600434596182715111750519401073294263908888716269351876953771571323118164169067898120013100308481056448024165981156290131301336482007139294516475912909687514375849165003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41df752b02025a5e
  have hBridge21 : q11EdgeS002G020082P06AtanShifted.hi = N3.frac (1853600434611977760006180573205296967877821361301569118012421432266253895759168220671772246904325606543711249925876133040686781099613674720166049450290691756509603386737223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9564817a2b026939
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1853600434596182715111750519401073294263908888716269351876953771571323118164169067898120013100308481056448024165981156290131301336482007139294516475912909687514375849165003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1853600434596182715111750519401073294263908888716269351876953771571323118164169067898120013100308481056448024165981156290131301336482007139294516475912909687514375849165003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G020082P06AtanSeries.lo) = q11EdgeS002G020082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1853600434611977760006180573205296967877821361301569118012421432266253895759168220671772246904325606543711249925876133040686781099613674720166049450290691756509603386737223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1853600434611977760006180573205296967877821361301569118012421432266253895759168220671772246904325606543711249925876133040686781099613674720166049450290691756509603386737223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G020082P06AtanSeries.hi) = q11EdgeS002G020082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G020082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0222913140199005 : q11EdgeS002G020082P06AtanPositive.lo = N3.frac (21307772543848519169966788054660101489051611452630357439875360894406363258425533431936833700795561744942965576071976961369542434360118420686937722528324252386975316345408789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_508abea92b3866f8 : q11EdgeS002G020082P06AtanPositive.hi = N3.frac (21307772543864314214934943048430666017932895990162456807916627875583298962741670014548431108029103153092587252486282114499528759466513059967114351163256738221014135645612729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P06AtanPositive_exact : atanP q11EdgeS002G020082P06AtanMagnitude = q11EdgeS002G020082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082P06AtanMagnitude q11EdgeS002G020082P06AtanReduced q11EdgeS002G020082P06AtanShifted q11EdgeS002G020082P06AtanPositive
    q11EdgeS002G020082P06AtanReduced_exact q11EdgeS002G020082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P06AtanMagnitude = N3.frac (1749423342974784403161) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (1749423342974784403161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1528336535299784403160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082P06AtanShifted.lo = N3.frac (1853600434596182715111750519401073294263908888716269351876953771571323118164169067898120013100308481056448024165981156290131301336482007139294516475912909687514375849165003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41df752b02025a5e
  have hBridge24 : q11EdgeS002G020082P06AtanShifted.hi = N3.frac (1853600434611977760006180573205296967877821361301569118012421432266253895759168220671772246904325606543711249925876133040686781099613674720166049450290691756509603386737223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9564817a2b026939
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1853600434611977760006180573205296967877821361301569118012421432266253895759168220671772246904325606543711249925876133040686781099613674720166049450290691756509603386737223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21307772543848519169966788054660101489051611452630357439875360894406363258425533431936833700795561744942965576071976961369542434360118420686937722528324252386975316345408789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P06AtanShifted.hi) = N3.frac (21307772543848519169966788054660101489051611452630357439875360894406363258425533431936833700795561744942965576071976961369542434360118420686937722528324252386975316345408789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1853600434596182715111750519401073294263908888716269351876953771571323118164169067898120013100308481056448024165981156290131301336482007139294516475912909687514375849165003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21307772543864314214934943048430666017932895990162456807916627875583298962741670014548431108029103153092587252486282114499528759466513059967114351163256738221014135645612729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P06AtanShifted.lo) = N3.frac (21307772543864314214934943048430666017932895990162456807916627875583298962741670014548431108029103153092587252486282114499528759466513059967114351163256738221014135645612729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082P06AtanPositive.lo = N3.frac (21307772543848519169966788054660101489051611452630357439875360894406363258425533431936833700795561744942965576071976961369542434360118420686937722528324252386975316345408789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0222913140199005
  have hBridge46 : q11EdgeS002G020082P06AtanPositive.hi = N3.frac (21307772543864314214934943048430666017932895990162456807916627875583298962741670014548431108029103153092587252486282114499528759466513059967114351163256738221014135645612729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508abea92b3866f8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21307772543848519169966788054660101489051611452630357439875360894406363258425533431936833700795561744942965576071976961369542434360118420686937722528324252386975316345408789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21307772543848519169966788054660101489051611452630357439875360894406363258425533431936833700795561744942965576071976961369542434360118420686937722528324252386975316345408789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P06AtanShifted.hi) = q11EdgeS002G020082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21307772543864314214934943048430666017932895990162456807916627875583298962741670014548431108029103153092587252486282114499528759466513059967114351163256738221014135645612729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21307772543864314214934943048430666017932895990162456807916627875583298962741670014548431108029103153092587252486282114499528759466513059967114351163256738221014135645612729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P06AtanShifted.lo) = q11EdgeS002G020082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082P06AtanValue_exact : atanI q11EdgeS002G020082P06AtanArgument = q11EdgeS002G020082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082P06AtanArgument q11EdgeS002G020082P06AtanMagnitude q11EdgeS002G020082P06AtanPositive q11EdgeS002G020082P06AtanValue
    q11EdgeS002G020082P06AtanMagnitude_exact q11EdgeS002G020082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P06AtanArgument = N3.frac (1749423342974784403161) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (1749423342974784403161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1749423342974784403161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P06AtanPositive.lo = N3.frac (21307772543848519169966788054660101489051611452630357439875360894406363258425533431936833700795561744942965576071976961369542434360118420686937722528324252386975316345408789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0222913140199005
  have hBridge10 : q11EdgeS002G020082P06AtanPositive.hi = N3.frac (21307772543864314214934943048430666017932895990162456807916627875583298962741670014548431108029103153092587252486282114499528759466513059967114351163256738221014135645612729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_508abea92b3866f8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1588888623352 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21307772543848519169966788054660101489051611452630357439875360894406363258425533431936833700795561744942965576071976961369542434360118420686937722528324252386975316345408789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2012299623507914617329732563075169591515204184132088601756706905872396299967708803260509367878323479088346728713964444112966919960492198375570467340711952072957197164899991552 rfl
  have hInt13 : (21307772543848519169966788054660101489051611452630357439875360894406363258425533431936833700795561744942965576071976961369542434360118420686937722528324252386975316345408789127 : Int) * 1099511627776 < ((1588888623352 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12732688369760256436144680426284750789644659912268896742470779061716638385937147729211180763003711796797822339938629895748052212150448554633147885185632239927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G020082P06AtanPositive.lo) = N3.frac (1588888623352) 1099511627776 := root129_rdn_cert (1588888623352 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1588888623354 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21307772543864314214934943048430666017932895990162456807916627875583298962741670014548431108029103153092587252486282114499528759466513059967114351163256738221014135645612729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4634147233970958847991864598422975334093282093365474472783349458611724464882214673721089896686009796068783549997575738604254009436905324553322470060450957213317128443444330495 rfl
  have hInt17 : (21307772543864314214934943048430666017932895990162456807916627875583298962741670014548431108029103153092587252486282114499528759466513059967114351163256738221014135645612729721 : Int) * 1099511627776 ≤ (1588888623354 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10110840759297212205482548390936945047066582003035510871444136508977310221022641858750600234196025479817385518655018601256765122674035428455395882465893234786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G020082P06AtanPositive.hi) = N3.frac (1588888623354) 1099511627776 := root129_rup_cert (1588888623354 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082P06AtanValue.lo = N3.frac (198611077919) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G020082P06AtanValue.hi = N3.frac (794444311677) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1588888623352 : Int) * 137438953472 = (198611077919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082P06AtanPositive.lo) = q11EdgeS002G020082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1588888623354 : Int) * 549755813888 = (794444311677 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082P06AtanPositive.hi) = q11EdgeS002G020082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082P06 : EV := ⟨⟨((-733111636731 : Rat) / 1099511627776), ((-91638954591 : Rat) / 137438953472)⟩, ⟨((371764148587 : Rat) / 1099511627776), ((92941037147 : Rat) / 274877906944)⟩, ⟨((198611077919 : Rat) / 137438953472), ((794444311677 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G020082P06AtU_exact : edge q11EdgeS002G020082P06U q11EdgeS002G020082Y = q11EdgeS002G020082P06 := by
  refine q11Edge082_exact q11EdgeS002G020082P06U q11EdgeS002G020082Y q11EdgeS002G020082P06LogArgument q11EdgeS002G020082P06AtanArgument q11EdgeS002G020082P06LogValue q11EdgeS002G020082P06AtanValue q11EdgeS002G020082P06
    q11EdgeS002G020082P06LogArgument_exact q11EdgeS002G020082P06AtanArgument_exact q11EdgeS002G020082P06LogValue_exact q11EdgeS002G020082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P06U = N3.frac (1749423342974784403161) (1257456665819175445000) := rfl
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
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (1749423342974784403161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1749423342974784403161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082P06LogValue.lo = N3.frac (371764148587) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G020082P06LogValue.hi = N3.frac (92941037147) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (371764148587 : Int) * (1099511627776 : Int) = (371764148587 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.lo) = N3.frac (371764148587) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (92941037147 : Int) * (274877906944 : Int) = (92941037147 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.hi) = N3.frac (92941037147) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082P06AtanValue.lo = N3.frac (198611077919) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G020082P06AtanValue.hi = N3.frac (794444311677) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((371764148587 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-727747479189 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.lo) - (1 : Rat)) = N3.frac (-727747479189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1749423342974784403161 : Int) * (-727747479189 : Int) * (1382588225492623254006079160320000 : Int) = (-1273138427884292721791171633316429 : Int) * 1257456665819175445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1273138427884292721791171633316429) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540073525583055958596124672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (198611077919 : Int) * (540073525583055958596124672 : Int) = (137219653706257475713515625 : Int) * 251491333163835089 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082P06AtanValue.lo) = N3.frac (137219653706257475713515625) (540073525583055958596124672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540073525583055958596124672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1273138427884292721791171633316429 : Int) * 540073525583055958596124672 + (137219653706257475713515625 : Int) * 1382588225492623254006079160320000) * (1382588225492623254006079160320000 : Int) = (-921856114396273583964571633316429 : Int) * 1382588225492623254006079160320000 * 540073525583055958596124672 := rfl
  have hBridge57 : ((q11EdgeS002G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P06AtanValue.lo)) = N3.frac (-921856114396273583964571633316429) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((92941037147 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181936869797 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.hi) - (1 : Rat)) = N3.frac (-181936869797) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345647056373155813501519790080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1749423342974784403161 : Int) * (-181936869797 : Int) * (345647056373155813501519790080000 : Int) = (-318284606970635824612049212228317 : Int) * 1257456665819175445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.hi) - (1 : Rat))) = N3.frac (-318284606970635824612049212228317) (345647056373155813501519790080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (794444311677 : Int) * (2160294102332223834384498688 : Int) = (548878614825720799128046875 : Int) * 251491333163835089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082P06AtanValue.hi) = N3.frac (548878614825720799128046875) (2160294102332223834384498688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345647056373155813501519790080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345647056373155813501519790080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-318284606970635824612049212228317 : Int) * 2160294102332223834384498688 + (548878614825720799128046875 : Int) * 345647056373155813501519790080000) * (345647056373155813501519790080000 : Int) = (-230464028598520496751561712228317 : Int) * 345647056373155813501519790080000 * 2160294102332223834384498688 := rfl
  have hBridge77 : ((q11EdgeS002G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P06AtanValue.hi)) = N3.frac (-230464028598520496751561712228317) (345647056373155813501519790080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1382588225492623254006079160320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-733111636731 : Int) * 1382588225492623254006079160320000 ≤ (-921856114396273583964571633316429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800696697632277783843506640388096 rfl
  have hInt80 : (-921856114396273583964571633316429 : Int) * 1099511627776 < ((-733111636731 : Int)+1) * 1382588225492623254006079160320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581891527860345470162572519931903 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P06AtanValue.lo))) = N3.frac (-733111636731) 1099511627776 := root129_rdn_cert (-733111636731 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345647056373155813501519790080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-733111636728 : Int)-1) * 345647056373155813501519790080000 < (-230464028598520496751561712228317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111301646430911352258789017387007 rfl
  have hInt84 : (-230464028598520496751561712228317 : Int) * 1099511627776 ≤ (-733111636728 : Int) * 345647056373155813501519790080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234345409942244461242730772692992 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P06AtanValue.hi))) = N3.frac (-733111636728) 1099511627776 := root129_rup_cert (-733111636728 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082P06.g.lo = N3.frac (-733111636731) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-733111636731 : Int) * 1099511627776 = (-733111636731 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P06AtanValue.lo))) = q11EdgeS002G020082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082P06.g.hi = N3.frac (-91638954591) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-733111636728 : Int) * 137438953472 = (-91638954591 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P06AtanValue.hi))) = q11EdgeS002G020082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082P06.l.lo = N3.frac (371764148587) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (371764148587 : Int) * 1099511627776 = (371764148587 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.lo) = q11EdgeS002G020082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082P06.l.hi = N3.frac (92941037147) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (92941037147 : Int) * 274877906944 = (92941037147 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P06LogValue.hi) = q11EdgeS002G020082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082P06.a.lo = N3.frac (198611077919) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (198611077919 : Int) * 137438953472 = (198611077919 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G020082P06AtanValue.lo = q11EdgeS002G020082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082P06.a.hi = N3.frac (794444311677) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (794444311677 : Int) * 549755813888 = (794444311677 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G020082P06AtanValue.hi = q11EdgeS002G020082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082P06_exact : edge (q11EdgeS002G020082X - pinnedEdge 6) q11EdgeS002G020082Y = q11EdgeS002G020082P06 := by
  rw [q11EdgeS002G020082P06U_exact]
  exact q11EdgeS002G020082P06AtU_exact

end Li2Lean.P0.Q11Data
end
