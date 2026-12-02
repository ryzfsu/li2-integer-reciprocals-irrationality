/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G035.Coordinates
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
def q11EdgeS002G035082P00U : Rat := ((10766214177038001601551 : Rat) / 5039444834987502245000)
def q11EdgeS002G035082P00LogArgument : Rat := ((116945631001643856706758106898774440965605601 : Rat) / 25396004244882213731232465343880040025000000)
def q11EdgeS002G035082P00AtanArgument : Rat := ((1196246019670889066839 : Rat) / 112998595850000000000)
theorem q11EdgeS002G035082P00U_exact : q11EdgeS002G035082X - pinnedEdge 0 = q11EdgeS002G035082P00U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 32 - (8 : Int) * 5039444834987502245000) * (5039444834987502245000 : Int) = (10766214177038001601551 : Int) * 5039444834987502245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G035082X - pinnedEdge 0) = N3.frac (10766214177038001601551) (5039444834987502245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082P00U = N3.frac (10766214177038001601551) (5039444834987502245000) := rfl
  have hInt9 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10766214177038001601551 : Int) * 5039444834987502245000 = (10766214177038001601551 : Int) * 5039444834987502245000 := rfl
  have hBridge12 : (q11EdgeS002G035082X - pinnedEdge 0) = q11EdgeS002G035082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082P00LogArgument_exact : q11EdgeS002G035082P00U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082P00LogArgument := by
  have hBridge1 : q11EdgeS002G035082P00U = N3.frac (10766214177038001601551) (5039444834987502245000) := rfl
  have hInt2 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10766214177038001601551 : Int) * (10766214177038001601551 : Int) * (25396004244882213731232465343880040025000000 : Int) = (115911367705854054091735606898774440965605601 : Int) * 5039444834987502245000 * 5039444834987502245000 := rfl
  have hBridge6 : (q11EdgeS002G035082P00U * q11EdgeS002G035082P00U) = N3.frac (115911367705854054091735606898774440965605601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00U ^ 2) = (q11EdgeS002G035082P00U * q11EdgeS002G035082P00U) := pow_two q11EdgeS002G035082P00U
  have hBridge8 : (q11EdgeS002G035082P00U ^ 2) = N3.frac (115911367705854054091735606898774440965605601) (25396004244882213731232465343880040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203397472530000000 : Int) * (203397472530000000 : Int) * (1015840169795288549249298613755201601 : Int) = (41370531831592104600900000000000000 : Int) * 1007888966997500449 * 1007888966997500449 := rfl
  have hBridge14 : (q11EdgeS002G035082Y * q11EdgeS002G035082Y) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G035082Y ^ 2) = (q11EdgeS002G035082Y * q11EdgeS002G035082Y) := pow_two q11EdgeS002G035082Y
  have hBridge16 : (q11EdgeS002G035082Y ^ 2) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := hBridge15.trans hBridge14
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((115911367705854054091735606898774440965605601 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 25396004244882213731232465343880040025000000) * (25396004244882213731232465343880040025000000 : Int) = (116945631001643856706758106898774440965605601 : Int) * 25396004244882213731232465343880040025000000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082P00U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (116945631001643856706758106898774440965605601) (25396004244882213731232465343880040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082P00LogArgument = N3.frac (116945631001643856706758106898774440965605601) (25396004244882213731232465343880040025000000) := rfl
  have hInt23 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116945631001643856706758106898774440965605601 : Int) * 25396004244882213731232465343880040025000000 = (116945631001643856706758106898774440965605601 : Int) * 25396004244882213731232465343880040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G035082P00U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082P00AtanArgument_exact : q11EdgeS002G035082P00U / q11EdgeS002G035082Y = q11EdgeS002G035082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G035082P00U = N3.frac (10766214177038001601551) (5039444834987502245000) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (112998595850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10766214177038001601551 : Int) * 1007888966997500449 * (112998595850000000000 : Int) = (1196246019670889066839 : Int) * 5039444834987502245000 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082P00U / q11EdgeS002G035082Y) = N3.frac (1196246019670889066839) (112998595850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082P00AtanArgument = N3.frac (1196246019670889066839) (112998595850000000000) := rfl
  have hInt10 : (112998595850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (112998595850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1196246019670889066839 : Int) * 112998595850000000000 = (1196246019670889066839 : Int) * 112998595850000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082P00U / q11EdgeS002G035082Y) = q11EdgeS002G035082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082P00LogK : Int := 2
def q11EdgeS002G035082P00LogDown : Rat := ((1265780630921 : Rat) / 1099511627776)
def q11EdgeS002G035082P00LogUp : Rat := ((632890315461 : Rat) / 549755813888)
def q11EdgeS002G035082P00LogY : Rat := ((166269003145 : Rat) / 2365292258697)
theorem q11EdgeS002G035082P00LogK_exact : logRed q11EdgeS002G035082P00LogArgument = q11EdgeS002G035082P00LogK := by
  have hBridge1 : q11EdgeS002G035082P00LogArgument = N3.frac (116945631001643856706758106898774440965605601) (25396004244882213731232465343880040025000000) := rfl
  have hInt2 : (25396004244882213731232465343880040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11331636538218182364641866519924368030245599 : Int) * 116945631001643856706758106898774440965605601 + (52180861700330635144322761748559093960462712 : Int) * 25396004244882213731232465343880040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082P00LogArgument.num = (116945631001643856706758106898774440965605601 : Int) ∧ q11EdgeS002G035082P00LogArgument.den = (25396004244882213731232465343880040025000000 : Nat) := N3.canonical hInt2 (-11331636538218182364641866519924368030245599) (52180861700330635144322761748559093960462712) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116945631001643856706758106898774440965605601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116945631001643856706758106898774440965605601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116945631001643856706758106898774440965605601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25396004244882213731232465343880040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25396004244882213731232465343880040025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25396004244882213731232465343880040025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101584016979528854924929861375520160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116945631001643856706758106898774440965605601 : Int) * 1 * (101584016979528854924929861375520160100000000 : Int) = (116945631001643856706758106898774440965605601 : Int) * 25396004244882213731232465343880040025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082P00LogArgument / pow2z (2 : Int)) = N3.frac (116945631001643856706758106898774440965605601) (101584016979528854924929861375520160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101584016979528854924929861375520160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101584016979528854924929861375520160099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116945631001643856706758106898774440965605601 : Int) * 3 ≤ (4 : Int) * 101584016979528854924929861375520160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55499174913183849579445124805757317503183197 rfl
  have hBridge42 : (q11EdgeS002G035082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101584016979528854924929861375520160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101584016979528854924929861375520160099999999 rfl
  have hInt45 : (2 : Int) * 101584016979528854924929861375520160100000000 ≤ (116945631001643856706758106898774440965605601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147668859045873860270414597945283002696816803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G035082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G035082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116945631001643856706758106898774440965605601 : Int) - (Nat.log2 25396004244882213731232465343880040025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G035082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G035082P00LogDown_exact : rdn (q11EdgeS002G035082P00LogArgument / pow2z q11EdgeS002G035082P00LogK) = q11EdgeS002G035082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G035082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P00LogArgument = N3.frac (116945631001643856706758106898774440965605601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101584016979528854924929861375520160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116945631001643856706758106898774440965605601 : Int) * 1 * (101584016979528854924929861375520160100000000 : Int) = (116945631001643856706758106898774440965605601 : Int) * 25396004244882213731232465343880040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P00LogArgument / pow2z q11EdgeS002G035082P00LogK) = N3.frac (116945631001643856706758106898774440965605601) (101584016979528854924929861375520160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101584016979528854924929861375520160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1265780630921 : Int) * 101584016979528854924929861375520160100000000 ≤ (116945631001643856706758106898774440965605601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71275491275702792576723689624501133032773376 rfl
  have hInt18 : (116945631001643856706758106898774440965605601 : Int) * 1099511627776 < ((1265780630921 : Int)+1) * 101584016979528854924929861375520160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30308525703826062348206171751019027067226623 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082P00LogArgument / pow2z q11EdgeS002G035082P00LogK)) = N3.frac (1265780630921) 1099511627776 := root129_rdn_cert (1265780630921 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P00LogDown = N3.frac (1265780630921) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265780630921 : Int) * 1099511627776 = (1265780630921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082P00LogArgument / pow2z q11EdgeS002G035082P00LogK)) = q11EdgeS002G035082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P00LogUp_exact : rup (q11EdgeS002G035082P00LogArgument / pow2z q11EdgeS002G035082P00LogK) = q11EdgeS002G035082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G035082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P00LogArgument = N3.frac (116945631001643856706758106898774440965605601) (25396004244882213731232465343880040025000000) := rfl
  have hInt10 : (25396004244882213731232465343880040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101584016979528854924929861375520160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116945631001643856706758106898774440965605601 : Int) * 1 * (101584016979528854924929861375520160100000000 : Int) = (116945631001643856706758106898774440965605601 : Int) * 25396004244882213731232465343880040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P00LogArgument / pow2z q11EdgeS002G035082P00LogK) = N3.frac (116945631001643856706758106898774440965605601) (101584016979528854924929861375520160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101584016979528854924929861375520160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1265780630922 : Int)-1) * 101584016979528854924929861375520160100000000 < (116945631001643856706758106898774440965605601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71275491275702792576723689624501133032773375 rfl
  have hInt18 : (116945631001643856706758106898774440965605601 : Int) * 1099511627776 ≤ (1265780630922 : Int) * 101584016979528854924929861375520160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30308525703826062348206171751019027067226624 rfl
  have hBridge19 : (rup (q11EdgeS002G035082P00LogArgument / pow2z q11EdgeS002G035082P00LogK)) = N3.frac (1265780630922) 1099511627776 := root129_rup_cert (1265780630922 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P00LogUp = N3.frac (632890315461) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265780630922 : Int) * 549755813888 = (632890315461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082P00LogArgument / pow2z q11EdgeS002G035082P00LogK)) = q11EdgeS002G035082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P00LogY_exact : logCoordinate q11EdgeS002G035082P00LogDown = q11EdgeS002G035082P00LogY := by
  have hBridge1 : q11EdgeS002G035082P00LogDown = N3.frac (1265780630921) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1265780630921 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (166269003145 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082P00LogDown - (1 : Rat)) = N3.frac (166269003145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1265780630921 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2365292258697 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082P00LogDown + (1 : Rat)) = N3.frac (2365292258697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166269003145 : Int) * 1099511627776 * (2365292258697 : Int) = (166269003145 : Int) * 1099511627776 * (2365292258697 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082P00LogDown - (1 : Rat)) / (q11EdgeS002G035082P00LogDown + (1 : Rat))) = N3.frac (166269003145) (2365292258697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082P00LogDown = ((q11EdgeS002G035082P00LogDown - (1 : Rat)) / (q11EdgeS002G035082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082P00LogDown = N3.frac (166269003145) (2365292258697) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt23 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166269003145 : Int) * 2365292258697 = (166269003145 : Int) * 2365292258697 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082P00LogDown = q11EdgeS002G035082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082P00LogH0 : Rat := ((20129658940609139435928931620443945559373782434060869744202831861842233312502451794622590381762099288036072415173695854634988 : Rat) / 20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513)
def q11EdgeS002G035082P00LogH1 : Rat := ((1200933404536251700198340749872382443192293078292514735568251546571276471230422375509321306524295059 : Rat) / 3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657)
def q11EdgeS002G035082P00LogH2 : Rat := ((644341898158224138959597932729577517160868606482484133574581051455397018848 : Rat) / 3210334582864730520602599081527570878774647023230256521425447190645469712365)
def q11EdgeS002G035082P00LogH3 : Rat := ((115208185140182011097982126803950578802662436991197 : Rat) / 803357240141146267514511514464411754151148641225679)
def q11EdgeS002G035082P00LogH4 : Rat := ((2288499651564185328612412 : Rat) / 20513560719857171897838633)
def q11EdgeS002G035082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P00LogP1 : Rat := ((27645381406832019891025 : Rat) / 5594607469051955972137809)
def q11EdgeS002G035082P00LogP2 : Rat := ((764267113129213551286221619661361252875550625 : Rat) / 31299632732771932500565383680431626785109687320481)
def q11EdgeS002G035082P00LogP3 : Rat := ((21128455839155544226311098153866515757469256067407351848899370640625 : Rat) / 175109159065348937487414495356049320660435292176195810259569846762480166129)
def q11EdgeS002G035082P00LogP4 : Rat := ((584104220210862104620692209709542229551274674425481903194254467613041769845353896937890625 : Rat) / 979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361)
def q11EdgeS002G035082P00LogP5 : Rat := ((16147783949069482955957995187961041894891192380694808228421266272560807348733600523111906301669541589005869140625 : Rat) / 5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049)
def q11EdgeS002G035082P00LogP6 : Rat := ((446411646147146012554275112445464928684176796703761954147551080002421806754916588427049117208384823076241651533549942799218222900390625 : Rat) / 30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641)
theorem q11EdgeS002G035082P00LogH6_exact : hsum (q11EdgeS002G035082P00LogY ^ 2) 6 0 = q11EdgeS002G035082P00LogH6 := by
  have hBridge1 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt2 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge6 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge8 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082P00LogH5_exact : hsum (q11EdgeS002G035082P00LogY ^ 2) 5 1 = q11EdgeS002G035082P00LogH5 := by
  have hBridge1 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt2 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge6 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge8 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27645381406832019891025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5594607469051955972137809 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH6)) = q11EdgeS002G035082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 5 0 q11EdgeS002G035082P00LogH6 q11EdgeS002G035082P00LogH5 q11EdgeS002G035082P00LogH6_exact hBridge32
theorem q11EdgeS002G035082P00LogH4_exact : hsum (q11EdgeS002G035082P00LogY ^ 2) 4 2 = q11EdgeS002G035082P00LogH4 := by
  have hBridge1 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt2 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge6 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge8 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P00LogH4 = N3.frac (2288499651564185328612412) (20513560719857171897838633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61540682159571515693515899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27645381406832019891025 : Int) * (1 : Int) * (61540682159571515693515899 : Int) = (27645381406832019891025 : Int) * 5594607469051955972137809 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH5) = N3.frac (27645381406832019891025) (61540682159571515693515899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61540682159571515693515899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20513560719857171897838633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61540682159571515693515899 + (27645381406832019891025 : Int) * 9) * (20513560719857171897838633 : Int) = (2288499651564185328612412 : Int) * 9 * 61540682159571515693515899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH5)) = N3.frac (2288499651564185328612412) (20513560719857171897838633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20513560719857171897838633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20513560719857171897838633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2288499651564185328612412 : Int) * 20513560719857171897838633 = (2288499651564185328612412 : Int) * 20513560719857171897838633 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH5)) = q11EdgeS002G035082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 4 1 q11EdgeS002G035082P00LogH5 q11EdgeS002G035082P00LogH4 q11EdgeS002G035082P00LogH5_exact hBridge32
theorem q11EdgeS002G035082P00LogH3_exact : hsum (q11EdgeS002G035082P00LogY ^ 2) 3 3 = q11EdgeS002G035082P00LogH3 := by
  have hBridge1 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt2 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge6 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge8 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P00LogH3 = N3.frac (115208185140182011097982126803950578802662436991197) (803357240141146267514511514464411754151148641225679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P00LogH4 = N3.frac (2288499651564185328612412) (20513560719857171897838633) := rfl
  have hInt19 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20513560719857171897838633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114765320020163752502073073494915964878735520175097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27645381406832019891025 : Int) * (2288499651564185328612412 : Int) * (114765320020163752502073073494915964878735520175097 : Int) = (63266445716894085129864758433516274846702402300 : Int) * 5594607469051955972137809 * 20513560719857171897838633 := rfl
  have hBridge23 : ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH4) = N3.frac (63266445716894085129864758433516274846702402300) (114765320020163752502073073494915964878735520175097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114765320020163752502073073494915964878735520175097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (803357240141146267514511514464411754151148641225679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114765320020163752502073073494915964878735520175097 + (63266445716894085129864758433516274846702402300 : Int) * 7) * (803357240141146267514511514464411754151148641225679 : Int) = (115208185140182011097982126803950578802662436991197 : Int) * 7 * 114765320020163752502073073494915964878735520175097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH4)) = N3.frac (115208185140182011097982126803950578802662436991197) (803357240141146267514511514464411754151148641225679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (803357240141146267514511514464411754151148641225679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (803357240141146267514511514464411754151148641225679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115208185140182011097982126803950578802662436991197 : Int) * 803357240141146267514511514464411754151148641225679 = (115208185140182011097982126803950578802662436991197 : Int) * 803357240141146267514511514464411754151148641225679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH4)) = q11EdgeS002G035082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 3 2 q11EdgeS002G035082P00LogH4 q11EdgeS002G035082P00LogH3 q11EdgeS002G035082P00LogH4_exact hBridge32
theorem q11EdgeS002G035082P00LogH2_exact : hsum (q11EdgeS002G035082P00LogY ^ 2) 2 4 = q11EdgeS002G035082P00LogH2 := by
  have hBridge1 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt2 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge6 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge8 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P00LogH2 = N3.frac (644341898158224138959597932729577517160868606482484133574581051455397018848) (3210334582864730520602599081527570878774647023230256521425447190645469712365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P00LogH3 = N3.frac (115208185140182011097982126803950578802662436991197) (803357240141146267514511514464411754151148641225679) := rfl
  have hInt19 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (803357240141146267514511514464411754151148641225679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642066916572946104120519816305514175754929404646051304285089438129093942473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27645381406832019891025 : Int) * (115208185140182011097982126803950578802662436991197 : Int) * (642066916572946104120519816305514175754929404646051304285089438129093942473 : Int) = (454996317055606967815623284812668281187840367286565857898322665260615275 : Int) * 5594607469051955972137809 * 803357240141146267514511514464411754151148641225679 := rfl
  have hBridge23 : ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH3) = N3.frac (454996317055606967815623284812668281187840367286565857898322665260615275) (642066916572946104120519816305514175754929404646051304285089438129093942473) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642066916572946104120519816305514175754929404646051304285089438129093942473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3210334582864730520602599081527570878774647023230256521425447190645469712365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 642066916572946104120519816305514175754929404646051304285089438129093942473 + (454996317055606967815623284812668281187840367286565857898322665260615275 : Int) * 5) * (3210334582864730520602599081527570878774647023230256521425447190645469712365 : Int) = (644341898158224138959597932729577517160868606482484133574581051455397018848 : Int) * 5 * 642066916572946104120519816305514175754929404646051304285089438129093942473 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH3)) = N3.frac (644341898158224138959597932729577517160868606482484133574581051455397018848) (3210334582864730520602599081527570878774647023230256521425447190645469712365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3210334582864730520602599081527570878774647023230256521425447190645469712365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3210334582864730520602599081527570878774647023230256521425447190645469712365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (644341898158224138959597932729577517160868606482484133574581051455397018848 : Int) * 3210334582864730520602599081527570878774647023230256521425447190645469712365 = (644341898158224138959597932729577517160868606482484133574581051455397018848 : Int) * 3210334582864730520602599081527570878774647023230256521425447190645469712365 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH3)) = q11EdgeS002G035082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 2 3 q11EdgeS002G035082P00LogH3 q11EdgeS002G035082P00LogH2 q11EdgeS002G035082P00LogH3_exact hBridge32
theorem q11EdgeS002G035082P00LogH1_exact : hsum (q11EdgeS002G035082P00LogY ^ 2) 1 5 = q11EdgeS002G035082P00LogH1 := by
  have hBridge1 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt2 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge6 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge8 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P00LogH1 = N3.frac (1200933404536251700198340749872382443192293078292514735568251546571276471230422375509321306524295059) (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P00LogH2 = N3.frac (644341898158224138959597932729577517160868606482484133574581051455397018848) (3210334582864730520602599081527570878774647023230256521425447190645469712365) := rfl
  have hInt19 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3210334582864730520602599081527570878774647023230256521425447190645469712365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27645381406832019891025 : Int) * (644341898158224138959597932729577517160868606482484133574581051455397018848 : Int) * (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 : Int) = (3562615506197244106612495234204598049604440250216494779274528674306595290670056017111604566207840 : Int) * 5594607469051955972137809 * 3210334582864730520602599081527570878774647023230256521425447190645469712365 := rfl
  have hBridge23 : ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH2) = N3.frac (3562615506197244106612495234204598049604440250216494779274528674306595290670056017111604566207840) (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 + (3562615506197244106612495234204598049604440250216494779274528674306595290670056017111604566207840 : Int) * 3) * (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 : Int) = (1200933404536251700198340749872382443192293078292514735568251546571276471230422375509321306524295059 : Int) * 3 * 3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH2)) = N3.frac (1200933404536251700198340749872382443192293078292514735568251546571276471230422375509321306524295059) (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1200933404536251700198340749872382443192293078292514735568251546571276471230422375509321306524295059 : Int) * 3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 = (1200933404536251700198340749872382443192293078292514735568251546571276471230422375509321306524295059 : Int) * 3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH2)) = q11EdgeS002G035082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 1 4 q11EdgeS002G035082P00LogH2 q11EdgeS002G035082P00LogH1 q11EdgeS002G035082P00LogH2_exact hBridge32
theorem q11EdgeS002G035082P00LogH0_exact : hsum (q11EdgeS002G035082P00LogY ^ 2) 0 6 = q11EdgeS002G035082P00LogH0 := by
  have hBridge1 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt2 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge6 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge8 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P00LogH0 = N3.frac (20129658940609139435928931620443945559373782434060869744202831861842233312502451794622590381762099288036072415173695854634988) (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P00LogH1 = N3.frac (1200933404536251700198340749872382443192293078292514735568251546571276471230422375509321306524295059) (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657) := rfl
  have hInt19 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27645381406832019891025 : Int) * (1200933404536251700198340749872382443192293078292514735568251546571276471230422375509321306524295059 : Int) * (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 : Int) = (33200262012609969285969630258835052909543706772172364039780348052873012954666833843420023599602360253662327550504125945475 : Int) * 5594607469051955972137809 * 3592112367090163368275184763914533535428065914126894722366931053690909627819256958476629105874261657 := rfl
  have hBridge23 : ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH1) = N3.frac (33200262012609969285969630258835052909543706772172364039780348052873012954666833843420023599602360253662327550504125945475) (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 + (33200262012609969285969630258835052909543706772172364039780348052873012954666833843420023599602360253662327550504125945475 : Int) * 1) * (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 : Int) = (20129658940609139435928931620443945559373782434060869744202831861842233312502451794622590381762099288036072415173695854634988 : Int) * 1 * 20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH1)) = N3.frac (20129658940609139435928931620443945559373782434060869744202831861842233312502451794622590381762099288036072415173695854634988) (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20129658940609139435928931620443945559373782434060869744202831861842233312502451794622590381762099288036072415173695854634988 : Int) * 20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 = (20129658940609139435928931620443945559373782434060869744202831861842233312502451794622590381762099288036072415173695854634988 : Int) * 20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P00LogY ^ 2) * q11EdgeS002G035082P00LogH1)) = q11EdgeS002G035082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 0 5 q11EdgeS002G035082P00LogH1 q11EdgeS002G035082P00LogH0 q11EdgeS002G035082P00LogH1_exact hBridge32
theorem q11EdgeS002G035082P00LogP0_exact : (q11EdgeS002G035082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P00LogP0 := by
  have hBridge1 : q11EdgeS002G035082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082P00LogP1_exact : (q11EdgeS002G035082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P00LogP1 := by
  have hBridge1 : q11EdgeS002G035082P00LogP1 = N3.frac (27645381406832019891025) (5594607469051955972137809) := rfl
  have hBridge2 : q11EdgeS002G035082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt4 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge8 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge10 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27645381406832019891025 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 1 * 5594607469051955972137809 := rfl
  have hBridge15 : (q11EdgeS002G035082P00LogP0 * (q11EdgeS002G035082P00LogY ^ 2)) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27645381406832019891025 : Int) * 5594607469051955972137809 = (27645381406832019891025 : Int) * 5594607469051955972137809 := rfl
  have hBridge19 : (q11EdgeS002G035082P00LogP0 * (q11EdgeS002G035082P00LogY ^ 2)) = q11EdgeS002G035082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 0 q11EdgeS002G035082P00LogP0 q11EdgeS002G035082P00LogP1 q11EdgeS002G035082P00LogP0_exact hBridge19
theorem q11EdgeS002G035082P00LogP2_exact : (q11EdgeS002G035082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P00LogP2 := by
  have hBridge1 : q11EdgeS002G035082P00LogP2 = N3.frac (764267113129213551286221619661361252875550625) (31299632732771932500565383680431626785109687320481) := rfl
  have hBridge2 : q11EdgeS002G035082P00LogP1 = N3.frac (27645381406832019891025) (5594607469051955972137809) := rfl
  have hBridge3 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt4 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge8 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge10 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge9.trans hBridge8
  have hInt11 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31299632732771932500565383680431626785109687320481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27645381406832019891025 : Int) * (27645381406832019891025 : Int) * (31299632732771932500565383680431626785109687320481 : Int) = (764267113129213551286221619661361252875550625 : Int) * 5594607469051955972137809 * 5594607469051955972137809 := rfl
  have hBridge15 : (q11EdgeS002G035082P00LogP1 * (q11EdgeS002G035082P00LogY ^ 2)) = N3.frac (764267113129213551286221619661361252875550625) (31299632732771932500565383680431626785109687320481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31299632732771932500565383680431626785109687320481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31299632732771932500565383680431626785109687320481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (764267113129213551286221619661361252875550625 : Int) * 31299632732771932500565383680431626785109687320481 = (764267113129213551286221619661361252875550625 : Int) * 31299632732771932500565383680431626785109687320481 := rfl
  have hBridge19 : (q11EdgeS002G035082P00LogP1 * (q11EdgeS002G035082P00LogY ^ 2)) = q11EdgeS002G035082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 1 q11EdgeS002G035082P00LogP1 q11EdgeS002G035082P00LogP2 q11EdgeS002G035082P00LogP1_exact hBridge19
theorem q11EdgeS002G035082P00LogP3_exact : (q11EdgeS002G035082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P00LogP3 := by
  have hBridge1 : q11EdgeS002G035082P00LogP3 = N3.frac (21128455839155544226311098153866515757469256067407351848899370640625) (175109159065348937487414495356049320660435292176195810259569846762480166129) := rfl
  have hBridge2 : q11EdgeS002G035082P00LogP2 = N3.frac (764267113129213551286221619661361252875550625) (31299632732771932500565383680431626785109687320481) := rfl
  have hBridge3 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt4 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge8 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge10 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge9.trans hBridge8
  have hInt11 : (31299632732771932500565383680431626785109687320481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (175109159065348937487414495356049320660435292176195810259569846762480166129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (764267113129213551286221619661361252875550625 : Int) * (27645381406832019891025 : Int) * (175109159065348937487414495356049320660435292176195810259569846762480166129 : Int) = (21128455839155544226311098153866515757469256067407351848899370640625 : Int) * 31299632732771932500565383680431626785109687320481 * 5594607469051955972137809 := rfl
  have hBridge15 : (q11EdgeS002G035082P00LogP2 * (q11EdgeS002G035082P00LogY ^ 2)) = N3.frac (21128455839155544226311098153866515757469256067407351848899370640625) (175109159065348937487414495356049320660435292176195810259569846762480166129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (175109159065348937487414495356049320660435292176195810259569846762480166129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (175109159065348937487414495356049320660435292176195810259569846762480166129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21128455839155544226311098153866515757469256067407351848899370640625 : Int) * 175109159065348937487414495356049320660435292176195810259569846762480166129 = (21128455839155544226311098153866515757469256067407351848899370640625 : Int) * 175109159065348937487414495356049320660435292176195810259569846762480166129 := rfl
  have hBridge19 : (q11EdgeS002G035082P00LogP2 * (q11EdgeS002G035082P00LogY ^ 2)) = q11EdgeS002G035082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 2 q11EdgeS002G035082P00LogP2 q11EdgeS002G035082P00LogP3 q11EdgeS002G035082P00LogP2_exact hBridge19
theorem q11EdgeS002G035082P00LogP4_exact : (q11EdgeS002G035082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P00LogP4 := by
  have hBridge1 : q11EdgeS002G035082P00LogP4 = N3.frac (584104220210862104620692209709542229551274674425481903194254467613041769845353896937890625) (979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361) := rfl
  have hBridge2 : q11EdgeS002G035082P00LogP3 = N3.frac (21128455839155544226311098153866515757469256067407351848899370640625) (175109159065348937487414495356049320660435292176195810259569846762480166129) := rfl
  have hBridge3 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt4 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge8 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge10 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge9.trans hBridge8
  have hInt11 : (175109159065348937487414495356049320660435292176195810259569846762480166129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21128455839155544226311098153866515757469256067407351848899370640625 : Int) * (27645381406832019891025 : Int) * (979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361 : Int) = (584104220210862104620692209709542229551274674425481903194254467613041769845353896937890625 : Int) * 175109159065348937487414495356049320660435292176195810259569846762480166129 * 5594607469051955972137809 := rfl
  have hBridge15 : (q11EdgeS002G035082P00LogP3 * (q11EdgeS002G035082P00LogY ^ 2)) = N3.frac (584104220210862104620692209709542229551274674425481903194254467613041769845353896937890625) (979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (584104220210862104620692209709542229551274674425481903194254467613041769845353896937890625 : Int) * 979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361 = (584104220210862104620692209709542229551274674425481903194254467613041769845353896937890625 : Int) * 979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361 := rfl
  have hBridge19 : (q11EdgeS002G035082P00LogP3 * (q11EdgeS002G035082P00LogY ^ 2)) = q11EdgeS002G035082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 3 q11EdgeS002G035082P00LogP3 q11EdgeS002G035082P00LogP4 q11EdgeS002G035082P00LogP3_exact hBridge19
theorem q11EdgeS002G035082P00LogP5_exact : (q11EdgeS002G035082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P00LogP5 := by
  have hBridge1 : q11EdgeS002G035082P00LogP5 = N3.frac (16147783949069482955957995187961041894891192380694808228421266272560807348733600523111906301669541589005869140625) (5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049) := rfl
  have hBridge2 : q11EdgeS002G035082P00LogP4 = N3.frac (584104220210862104620692209709542229551274674425481903194254467613041769845353896937890625) (979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361) := rfl
  have hBridge3 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt4 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge8 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge10 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge9.trans hBridge8
  have hInt11 : (979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (584104220210862104620692209709542229551274674425481903194254467613041769845353896937890625 : Int) * (27645381406832019891025 : Int) * (5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049 : Int) = (16147783949069482955957995187961041894891192380694808228421266272560807348733600523111906301669541589005869140625 : Int) * 979667009206408191347777662885781873298563431125516742463708469188429898496160988675444301602071361 * 5594607469051955972137809 := rfl
  have hBridge15 : (q11EdgeS002G035082P00LogP4 * (q11EdgeS002G035082P00LogY ^ 2)) = N3.frac (16147783949069482955957995187961041894891192380694808228421266272560807348733600523111906301669541589005869140625) (5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16147783949069482955957995187961041894891192380694808228421266272560807348733600523111906301669541589005869140625 : Int) * 5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049 = (16147783949069482955957995187961041894891192380694808228421266272560807348733600523111906301669541589005869140625 : Int) * 5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049 := rfl
  have hBridge19 : (q11EdgeS002G035082P00LogP4 * (q11EdgeS002G035082P00LogY ^ 2)) = q11EdgeS002G035082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 4 q11EdgeS002G035082P00LogP4 q11EdgeS002G035082P00LogP5 q11EdgeS002G035082P00LogP4_exact hBridge19
theorem q11EdgeS002G035082P00LogP6_exact : (q11EdgeS002G035082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P00LogP6 := by
  have hBridge1 : q11EdgeS002G035082P00LogP6 = N3.frac (446411646147146012554275112445464928684176796703761954147551080002421806754916588427049117208384823076241651533549942799218222900390625) (30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641) := rfl
  have hBridge2 : q11EdgeS002G035082P00LogP5 = N3.frac (16147783949069482955957995187961041894891192380694808228421266272560807348733600523111906301669541589005869140625) (5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049) := rfl
  have hBridge3 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hInt4 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge8 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge10 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge9.trans hBridge8
  have hInt11 : (5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16147783949069482955957995187961041894891192380694808228421266272560807348733600523111906301669541589005869140625 : Int) * (27645381406832019891025 : Int) * (30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641 : Int) = (446411646147146012554275112445464928684176796703761954147551080002421806754916588427049117208384823076241651533549942799218222900390625 : Int) * 5480852366889962581811716906414121047217519652896917467317195867397098263513032262030682824953408253031566387533597744188049 * 5594607469051955972137809 := rfl
  have hBridge15 : (q11EdgeS002G035082P00LogP5 * (q11EdgeS002G035082P00LogY ^ 2)) = N3.frac (446411646147146012554275112445464928684176796703761954147551080002421806754916588427049117208384823076241651533549942799218222900390625) (30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (446411646147146012554275112445464928684176796703761954147551080002421806754916588427049117208384823076241651533549942799218222900390625 : Int) * 30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641 = (446411646147146012554275112445464928684176796703761954147551080002421806754916588427049117208384823076241651533549942799218222900390625 : Int) * 30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641 := rfl
  have hBridge19 : (q11EdgeS002G035082P00LogP5 * (q11EdgeS002G035082P00LogY ^ 2)) = q11EdgeS002G035082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00LogY ^ 2) 5 q11EdgeS002G035082P00LogP5 q11EdgeS002G035082P00LogP6 q11EdgeS002G035082P00LogP5_exact hBridge19
def q11EdgeS002G035082P00LogPositive : QI := ⟨((1679083212983 : Rat) / 1099511627776), ((1679083212985 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082P00LogPositive_exact : logPos q11EdgeS002G035082P00LogArgument q11EdgeS002G035082P00LogK = q11EdgeS002G035082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082P00LogArgument q11EdgeS002G035082P00LogK q11EdgeS002G035082P00LogDown q11EdgeS002G035082P00LogUp q11EdgeS002G035082P00LogY q11EdgeS002G035082P00LogH0 q11EdgeS002G035082P00LogP6 q11EdgeS002G035082P00LogPositive
    q11EdgeS002G035082P00LogDown_exact q11EdgeS002G035082P00LogUp_exact q11EdgeS002G035082P00LogY_exact q11EdgeS002G035082P00LogH0_exact q11EdgeS002G035082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P00LogDown = N3.frac (1265780630921) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082P00LogUp = N3.frac (632890315461) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G035082P00LogY = N3.frac (166269003145) (2365292258697) := rfl
  have hBridge7 : q11EdgeS002G035082P00LogH0 = N3.frac (20129658940609139435928931620443945559373782434060869744202831861842233312502451794622590381762099288036072415173695854634988) (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513) := rfl
  have hBridge8 : q11EdgeS002G035082P00LogP6 = N3.frac (446411646147146012554275112445464928684176796703761954147551080002421806754916588427049117208384823076241651533549942799218222900390625) (30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1265780630921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265780630920 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2365292258697 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2365292258696 rfl
  have hInt15 : (0 : Int) * 2365292258697 ≤ (166269003145 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166269003145 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G035082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166269003145 : Int) * (20129658940609139435928931620443945559373782434060869744202831861842233312502451794622590381762099288036072415173695854634988 : Int) * (47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561 : Int) = (3346938325703918373088211057596084330507728215759412506620295996354552496130293925260314374273249237164271985271962981775578282599037260 : Int) * 2365292258697 * 20096458678596529466642961990185110506464238727288697380163051513789360299547784960779170358162496927782410087623191728689513 := rfl
  have hBridge21 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogH0) = N3.frac (3346938325703918373088211057596084330507728215759412506620295996354552496130293925260314374273249237164271985271962981775578282599037260) (47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3346938325703918373088211057596084330507728215759412506620295996354552496130293925260314374273249237164271985271962981775578282599037260 : Int) * (47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561 : Int) = (6693876651407836746176422115192168661015456431518825013240591992709104992260587850520628748546498474328543970543925963551156565198074520 : Int) * 1 * 47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogH0)) = N3.frac (6693876651407836746176422115192168661015456431518825013240591992709104992260587850520628748546498474328543970543925963551156565198074520) (47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (72527471188995007703611564647280453054505445790731966188815792948334157489127431306084485743829872500404539083324076955336521445921129684534275849088706964092777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166269003145 : Int) * (446411646147146012554275112445464928684176796703761954147551080002421806754916588427049117208384823076241651533549942799218222900390625 : Int) * (72527471188995007703611564647280453054505445790731966188815792948334157489127431306084485743829872500404539083324076955336521445921129684534275849088706964092777 : Int) = (74224419397204447494160978154390236868376592522873821987490516314970817994949808485389700272190409768433891733611809512297784806966359849853515625 : Int) * 2365292258697 * 30663217588573675974199934363148411744131706706441249686120708520540053976835455267545281680091987672408989754387895644364874161693896008107438844641 := rfl
  have hBridge31 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) = N3.frac (74224419397204447494160978154390236868376592522873821987490516314970817994949808485389700272190409768433891733611809512297784806966359849853515625) (72527471188995007703611564647280453054505445790731966188815792948334157489127431306084485743829872500404539083324076955336521445921129684534275849088706964092777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2365292258697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (166269003145 : Int) * (166269003145 : Int) * (5594607469051955972137809 : Int) = (27645381406832019891025 : Int) * 2365292258697 * 2365292258697 := rfl
  have hBridge36 : (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) = N3.frac (27645381406832019891025) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G035082P00LogY ^ 2) = (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogY) := pow_two q11EdgeS002G035082P00LogY
  have hBridge38 : (q11EdgeS002G035082P00LogY ^ 2) = N3.frac (27645381406832019891025) (5594607469051955972137809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5594607469051955972137809 - (27645381406832019891025 : Int) * 1) * (5594607469051955972137809 : Int) = (5566962087645123952246784 : Int) * 1 * 5594607469051955972137809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2)) = N3.frac (5566962087645123952246784) (5594607469051955972137809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (72527471188995007703611564647280453054505445790731966188815792948334157489127431306084485743829872500404539083324076955336521445921129684534275849088706964092777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5594607469051955972137809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72169081504895766189509603975742342242455438069227939122654855800955001964523153260961102288635343852190220486728479022936855391462561137964434105788664435965952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5566962087645123952246784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (74224419397204447494160978154390236868376592522873821987490516314970817994949808485389700272190409768433891733611809512297784806966359849853515625 : Int) * 5594607469051955972137809 * (72169081504895766189509603975742342242455438069227939122654855800955001964523153260961102288635343852190220486728479022936855391462561137964434105788664435965952 : Int) = (74224419397204447494160978154390236868376592522873821987490516314970817994949808485389700272190409768433891733611809512297784806966359849853515625 : Int) * 72527471188995007703611564647280453054505445790731966188815792948334157489127431306084485743829872500404539083324076955336521445921129684534275849088706964092777 * (5566962087645123952246784 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) / ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2))) = N3.frac (74224419397204447494160978154390236868376592522873821987490516314970817994949808485389700272190409768433891733611809512297784806966359849853515625) (72169081504895766189509603975742342242455438069227939122654855800955001964523153260961102288635343852190220486728479022936855391462561137964434105788664435965952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (72169081504895766189509603975742342242455438069227939122654855800955001964523153260961102288635343852190220486728479022936855391462561137964434105788664435965952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36084540752447883094754801987871171121227719034613969561327427900477500982261576630480551144317671926095110243364239511468427695731280568982217052894332217982976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (74224419397204447494160978154390236868376592522873821987490516314970817994949808485389700272190409768433891733611809512297784806966359849853515625 : Int) * (36084540752447883094754801987871171121227719034613969561327427900477500982261576630480551144317671926095110243364239511468427695731280568982217052894332217982976 : Int) = (74224419397204447494160978154390236868376592522873821987490516314970817994949808485389700272190409768433891733611809512297784806966359849853515625 : Int) * 1 * 72169081504895766189509603975742342242455438069227939122654855800955001964523153260961102288635343852190220486728479022936855391462561137964434105788664435965952 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) / ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2)))) = N3.frac (74224419397204447494160978154390236868376592522873821987490516314970817994949808485389700272190409768433891733611809512297784806966359849853515625) (36084540752447883094754801987871171121227719034613969561327427900477500982261576630480551144317671926095110243364239511468427695731280568982217052894332217982976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G035082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G035082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G035082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G035082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((632890315461 : Int) * 1099511627776 - (1265780630921 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G035082P00LogUp - q11EdgeS002G035082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1265780630921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1265780630921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1265780630921 : Int) = (1 : Int) * 1099511627776 * (1265780630921 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G035082P00LogUp - q11EdgeS002G035082P00LogDown) / q11EdgeS002G035082P00LogDown) = N3.frac (1) (1265780630921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36084540752447883094754801987871171121227719034613969561327427900477500982261576630480551144317671926095110243364239511468427695731280568982217052894332217982976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6693876651407836746176422115192168661015456431518825013240591992709104992260587850520628748546498474328543970543925963551156565198074520 : Int) * 36084540752447883094754801987871171121227719034613969561327427900477500982261576630480551144317671926095110243364239511468427695731280568982217052894332217982976 - (74224419397204447494160978154390236868376592522873821987490516314970817994949808485389700272190409768433891733611809512297784806966359849853515625 : Int) * 47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561) * (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 : Int) = (55896836306639667284174044435460067573626262882273499476266641569630436589581645683252006155519216039917547799291418006284925748925964925478712408419768604843645 : Int) * 47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561 * 36084540752447883094754801987871171121227719034613969561327427900477500982261576630480551144317671926095110243364239511468427695731280568982217052894332217982976 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) / ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2))))) = N3.frac (55896836306639667284174044435460067573626262882273499476266641569630436589581645683252006155519216039917547799291418006284925748925964925478712408419768604843645) (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G035082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((55896836306639667284174044435460067573626262882273499476266641569630436589581645683252006155519216039917547799291418006284925748925964925478712408419768604843645 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736) * (189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000 : Int) = (289038937264706141712163122937054278688287605700752075670115812740542119455250783928170813900200292453802951101661432376151115666576682659098199977222380076474758556107753055137 : Int) * 396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) / ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2))))) + ((q11EdgeS002G035082P00LogK : Rat) * L2.lo)) = N3.frac (289038937264706141712163122937054278688287605700752075670115812740542119455250783928170813900200292453802951101661432376151115666576682659098199977222380076474758556107753055137) (189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36084540752447883094754801987871171121227719034613969561327427900477500982261576630480551144317671926095110243364239511468427695731280568982217052894332217982976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6693876651407836746176422115192168661015456431518825013240591992709104992260587850520628748546498474328543970543925963551156565198074520 : Int) * 36084540752447883094754801987871171121227719034613969561327427900477500982261576630480551144317671926095110243364239511468427695731280568982217052894332217982976 + (74224419397204447494160978154390236868376592522873821987490516314970817994949808485389700272190409768433891733611809512297784806966359849853515625 : Int) * 47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561) * (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 : Int) = (55896836306641300221400782933304939115145659467484603761302144793714161380940575041247895051305894613323535988306323551903065208735235476744465668336465382187395 : Int) * 47533998139708513152101248283823258374973344838525303637124770597194801064404120797564611413487922828871780047500576848192306219586944561 * 36084540752447883094754801987871171121227719034613969561327427900477500982261576630480551144317671926095110243364239511468427695731280568982217052894332217982976 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) / ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2))))) = N3.frac (55896836306641300221400782933304939115145659467484603761302144793714161380940575041247895051305894613323535988306323551903065208735235476744465668336465382187395) (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1265780630921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((55896836306641300221400782933304939115145659467484603761302144793714161380940575041247895051305894613323535988306323551903065208735235476744465668336465382187395 : Int) * 1265780630921 + (1 : Int) * 396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736) * (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 : Int) = (55896836306954885323416536512253128404197507691071934763086254740578679639402968477274019884923569020954198073694062841320773195839164890271930610188205660545411 : Int) * 396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 * 1265780630921 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) / ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2))))) + ((q11EdgeS002G035082P00LogUp - q11EdgeS002G035082P00LogDown) / q11EdgeS002G035082P00LogDown)) = N3.frac (55896836306954885323416536512253128404197507691071934763086254740578679639402968477274019884923569020954198073694062841320773195839164890271930610188205660545411) (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G035082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((55896836306954885323416536512253128404197507691071934763086254740578679639402968477274019884923569020954198073694062841320773195839164890271930610188205660545411 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736) * (189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000 : Int) = (289038937264856449386588415893095097026040830289399727843866987185556000366205510246450327617381549542896742300190501140556337544755857670754733986714550995997699561415749475423 : Int) * 396929948276926714042302821866582882333504909380753665174601706905252510804877342935286062587494391187046212677006634626152704653044086258804387581837654397812736 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) / ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2))))) + ((q11EdgeS002G035082P00LogUp - q11EdgeS002G035082P00LogDown) / q11EdgeS002G035082P00LogDown)) + ((q11EdgeS002G035082P00LogK : Rat) * L2.hi)) = N3.frac (289038937264856449386588415893095097026040830289399727843866987185556000366205510246450327617381549542896742300190501140556337544755857670754733986714550995997699561415749475423) (189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1679083212983 : Int) * 189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000 ≤ (289038937264706141712163122937054278688287605700752075670115812740542119455250783928170813900200292453802951101661432376151115666576682659098199977222380076474758556107753055137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181198326757176834663793729971022626494003905088114610907950371251073946185492679928045510249276273886655094510397562474242458778538283073975012363156772858618988507519948685312 rfl
  have hInt114 : (289038937264706141712163122937054278688287605700752075670115812740542119455250783928170813900200292453802951101661432376151115666576682659098199977222380076474758556107753055137 : Int) * 1099511627776 < ((1679083212983 : Int)+1) * 189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8072621784906292378167378173061770981002632054044691409955868690166608054198741073048384035684659411001066167038615078053562040669903199029704310616827909381011492480051314687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) / ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2))))) + ((q11EdgeS002G035082P00LogK : Rat) * L2.lo))) = N3.frac (1679083212983) 1099511627776 := root129_rdn_cert (1679083212983 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1679083212985 : Int)-1) * 189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000 < (289038937264856449386588415893095097026040830289399727843866987185556000366205510246450327617381549542896742300190501140556337544755857670754733986714550995997699561415749475423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157192413989672611023939604669096751075885420027773902618989738628678236397896849858636096431769158018757307837583940673179130010589579804010978542062734211631988805360836149247 rfl
  have hInt118 : (289038937264856449386588415893095097026040830289399727843866987185556000366205510246450327617381549542896742300190501140556337544755857670754733986714550995997699561415749475423 : Int) * 1099511627776 ≤ (1679083212985 : Int) * 189270948542083127041961108144084397475006537142159302317906239941240554239691421001093894284960933297656160677436177552296020819208186273004716673773600768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32078534552410516018021503474987646399121117114385399698916501312562317841794571142457797853191775278898852839852236879116890808618606468993738131710866556368011194639163850752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) / ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2))))) + ((q11EdgeS002G035082P00LogUp - q11EdgeS002G035082P00LogDown) / q11EdgeS002G035082P00LogDown)) + ((q11EdgeS002G035082P00LogK : Rat) * L2.hi))) = N3.frac (1679083212985) 1099511627776 := root129_rup_cert (1679083212985 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G035082P00LogPositive.lo = N3.frac (1679083212983) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G035082P00LogPositive.hi = N3.frac (1679083212985) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1679083212983 : Int) * 1099511627776 = (1679083212983 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) / ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2))))) + ((q11EdgeS002G035082P00LogK : Rat) * L2.lo))) = q11EdgeS002G035082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1679083212985 : Int) * 1099511627776 = (1679083212985 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P00LogY * q11EdgeS002G035082P00LogP6) / ((1 : Rat) - (q11EdgeS002G035082P00LogY ^ 2))))) + ((q11EdgeS002G035082P00LogUp - q11EdgeS002G035082P00LogDown) / q11EdgeS002G035082P00LogDown)) + ((q11EdgeS002G035082P00LogK : Rat) * L2.hi))) = q11EdgeS002G035082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G035082P00LogValue : QI := ⟨((1679083212983 : Rat) / 1099511627776), ((1679083212985 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082P00LogValue_exact : logI q11EdgeS002G035082P00LogArgument = q11EdgeS002G035082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082P00LogArgument q11EdgeS002G035082P00LogK q11EdgeS002G035082P00LogPositive q11EdgeS002G035082P00LogValue q11EdgeS002G035082P00LogK_exact q11EdgeS002G035082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P00LogArgument = N3.frac (116945631001643856706758106898774440965605601) (25396004244882213731232465343880040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25396004244882213731232465343880040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25396004244882213731232465343880040024999999 rfl
  have hInt7 : (0 : Int) * 25396004244882213731232465343880040025000000 < (116945631001643856706758106898774440965605601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116945631001643856706758106898774440965605600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P00LogPositive.lo = N3.frac (1679083212983) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G035082P00LogPositive.hi = N3.frac (1679083212985) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G035082P00LogValue.lo = N3.frac (1679083212983) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G035082P00LogValue.hi = N3.frac (1679083212985) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1679083212983 : Int) * 1099511627776 = (1679083212983 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G035082P00LogPositive.lo = q11EdgeS002G035082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1679083212985 : Int) * 1099511627776 = (1679083212985 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G035082P00LogPositive.hi = q11EdgeS002G035082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082P00AtanMagnitude : Rat := ((1196246019670889066839 : Rat) / 112998595850000000000)
def q11EdgeS002G035082P00AtanReduced : Rat := ((112998595850000000000 : Rat) / 1196246019670889066839)
def q11EdgeS002G035082P00AtanRatio : Rat := ((112998595850000000000 : Rat) / 1196246019670889066839)
def q11EdgeS002G035082P00AtanDown : Rat := ((103860968409 : Rat) / 1099511627776)
def q11EdgeS002G035082P00AtanUp : Rat := ((51930484205 : Rat) / 549755813888)
def q11EdgeS002G035082P00AtanIndex : Nat := 0
theorem q11EdgeS002G035082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082P00AtanArgument = q11EdgeS002G035082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082P00AtanArgument = N3.frac (1196246019670889066839) (112998595850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (112998595850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112998595849999999999 rfl
  have hInt5 : (0 : Int) * 112998595850000000000 ≤ (1196246019670889066839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196246019670889066839 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082P00AtanMagnitude = N3.frac (1196246019670889066839) (112998595850000000000) := rfl
  have hInt8 : (112998595850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112998595850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1196246019670889066839 : Int) * 112998595850000000000 = (1196246019670889066839 : Int) * 112998595850000000000 := rfl
  have hBridge11 : q11EdgeS002G035082P00AtanArgument = q11EdgeS002G035082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082P00AtanMagnitude = q11EdgeS002G035082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G035082P00AtanMagnitude = N3.frac (1196246019670889066839) (112998595850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (112998595850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112998595849999999999 rfl
  have hInt5 : (1 : Int) * 112998595850000000000 < (1196246019670889066839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083247423820889066838 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (112998595850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1196246019670889066839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1196246019670889066839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 112998595850000000000 * (1196246019670889066839 : Int) = (112998595850000000000 : Int) * 1 * (1196246019670889066839 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082P00AtanMagnitude) = N3.frac (112998595850000000000) (1196246019670889066839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082P00AtanReduced = N3.frac (112998595850000000000) (1196246019670889066839) := rfl
  have hInt14 : (1196246019670889066839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1196246019670889066839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (112998595850000000000 : Int) * 1196246019670889066839 = (112998595850000000000 : Int) * 1196246019670889066839 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082P00AtanMagnitude) = q11EdgeS002G035082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082P00AtanIndex_exact : atIdx q11EdgeS002G035082P00AtanReduced = q11EdgeS002G035082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G035082P00AtanReduced = N3.frac (112998595850000000000) (1196246019670889066839) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1196246019670889066839 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196246019670889066838 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (112998595850000000000 : Int) * 8 < (1 : Int) * 1196246019670889066839 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292257252870889066838 rfl
  have hBridge13 : q11EdgeS002G035082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G035082P00AtanIndex]
theorem q11EdgeS002G035082P00AtanRatio_exact : (q11EdgeS002G035082P00AtanReduced - (q11EdgeS002G035082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082P00AtanReduced * ((q11EdgeS002G035082P00AtanIndex : Rat) / 4)) = q11EdgeS002G035082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G035082P00AtanReduced = N3.frac (112998595850000000000) (1196246019670889066839) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G035082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G035082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1196246019670889066839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1196246019670889066839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((112998595850000000000 : Int) * 1 - (0 : Int) * 1196246019670889066839) * (1196246019670889066839 : Int) = (112998595850000000000 : Int) * 1196246019670889066839 * 1 := rfl
  have hBridge16 : (q11EdgeS002G035082P00AtanReduced - ((q11EdgeS002G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (112998595850000000000) (1196246019670889066839) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1196246019670889066839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112998595850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1196246019670889066839 * 1 := rfl
  have hBridge22 : (q11EdgeS002G035082P00AtanReduced * ((q11EdgeS002G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082P00AtanReduced * ((q11EdgeS002G035082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1196246019670889066839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1196246019670889066839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (112998595850000000000 : Int) * 1 * (1196246019670889066839 : Int) = (112998595850000000000 : Int) * 1196246019670889066839 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P00AtanReduced - ((q11EdgeS002G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P00AtanReduced * ((q11EdgeS002G035082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (112998595850000000000) (1196246019670889066839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082P00AtanRatio = N3.frac (112998595850000000000) (1196246019670889066839) := rfl
  have hInt35 : (1196246019670889066839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1196246019670889066839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (112998595850000000000 : Int) * 1196246019670889066839 = (112998595850000000000 : Int) * 1196246019670889066839 := rfl
  have hBridge38 : ((q11EdgeS002G035082P00AtanReduced - ((q11EdgeS002G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P00AtanReduced * ((q11EdgeS002G035082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082P00AtanDown_exact : rdn q11EdgeS002G035082P00AtanRatio = q11EdgeS002G035082P00AtanDown := by
  have hBridge1 : q11EdgeS002G035082P00AtanRatio = N3.frac (112998595850000000000) (1196246019670889066839) := rfl
  have hInt2 : 0 < (1196246019670889066839 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103860968409 : Int) * 1196246019670889066839 ≤ (112998595850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1005656381691131510849 rfl
  have hInt4 : (112998595850000000000 : Int) * 1099511627776 < ((103860968409 : Int)+1) * 1196246019670889066839 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190589637979757555989 rfl
  have hBridge5 : (rdn q11EdgeS002G035082P00AtanRatio) = N3.frac (103860968409) 1099511627776 := root129_rdn_cert (103860968409 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103860968409 : Int) * 1099511627776 = (103860968409 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082P00AtanRatio) = q11EdgeS002G035082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082P00AtanUp_exact : rup q11EdgeS002G035082P00AtanRatio = q11EdgeS002G035082P00AtanUp := by
  have hBridge1 : q11EdgeS002G035082P00AtanRatio = N3.frac (112998595850000000000) (1196246019670889066839) := rfl
  have hInt2 : 0 < (1196246019670889066839 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103860968410 : Int)-1) * 1196246019670889066839 < (112998595850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005656381691131510848 rfl
  have hInt4 : (112998595850000000000 : Int) * 1099511627776 ≤ (103860968410 : Int) * 1196246019670889066839 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190589637979757555990 rfl
  have hBridge5 : (rup q11EdgeS002G035082P00AtanRatio) = N3.frac (103860968410) 1099511627776 := root129_rup_cert (103860968410 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P00AtanUp = N3.frac (51930484205) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103860968410 : Int) * 549755813888 = (51930484205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082P00AtanRatio) = q11EdgeS002G035082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082P00AtanH0 : Rat := ((90111362855787089803762933275756324084063631090860565496275298999929548540655059472187825969376063802668017760816389541767 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G035082P00AtanH1 : Rat := ((74361837318116864967197334348376491432266226084528375653656973158244732009856330129119011325925659 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G035082P00AtanH2 : Rat := ((12289645692132261640769338508049739127142181592171599478350682593951183207 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G035082P00AtanH3 : Rat := ((1451432837542827795952697441014006886357405631445 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G035082P00AtanH4 : Rat := ((1200100009902838477986037 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G035082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P00AtanP1 : Rat := ((10787100758855295991281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G035082P00AtanP2 : Rat := ((116361542781696502636454804214697348428020961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G035082P00AtanP3 : Rat := ((1255203686442011333196108217382440803706859362216134872915541241041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G035082P00AtanP4 : Rat := ((13540008638536585456619315097525557729313856378250825665003373104316322613424799055363521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G035082P00AtanP5 : Rat := ((146057437459665264100280442081262972835643670046058502508088644512133192764512114235547281411054293093501460401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G035082P00AtanP6 : Rat := ((1575536294457615105558432409300458935172695963679642395579084412177598605795653322707881515397448598190076114408451127550894462763681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G035082P00AtanH6_exact : hsum (-q11EdgeS002G035082P00AtanDown ^ 2) 6 0 = q11EdgeS002G035082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge8 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (-10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082P00AtanH5_exact : hsum (-q11EdgeS002G035082P00AtanDown ^ 2) 5 1 = q11EdgeS002G035082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge8 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (-10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10787100758855295991281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH6)) = q11EdgeS002G035082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P00AtanDown ^ 2) 5 0 q11EdgeS002G035082P00AtanH6 q11EdgeS002G035082P00AtanH5 q11EdgeS002G035082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bf007731fc7da465 : q11EdgeS002G035082P00AtanH4 = N3.frac (1200100009902838477986037) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanH4_exact : hsum (-q11EdgeS002G035082P00AtanDown ^ 2) 4 2 = q11EdgeS002G035082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge8 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (-10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P00AtanH4 = N3.frac (1200100009902838477986037) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf007731fc7da465
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-10787100758855295991281 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-980645523532299635571 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH5) = N3.frac (-980645523532299635571) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-980645523532299635571 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200100009902838477986037 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH5)) = N3.frac (1200100009902838477986037) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200100009902838477986037 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200100009902838477986037 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH5)) = q11EdgeS002G035082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P00AtanDown ^ 2) 4 1 q11EdgeS002G035082P00AtanH5 q11EdgeS002G035082P00AtanH4 q11EdgeS002G035082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80bf5053ba55a6c0 : q11EdgeS002G035082P00AtanH3 = N3.frac (1451432837542827795952697441014006886357405631445) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanH3_exact : hsum (-q11EdgeS002G035082P00AtanDown ^ 2) 3 3 = q11EdgeS002G035082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge8 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (-10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P00AtanH3 = N3.frac (1451432837542827795952697441014006886357405631445) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80bf5053ba55a6c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P00AtanH4 = N3.frac (1200100009902838477986037) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf007731fc7da465
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-10787100758855295991281 : Int) * (1200100009902838477986037 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1438399969725017464426770243182304756932415933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH4) = N3.frac (-1438399969725017464426770243182304756932415933) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1438399969725017464426770243182304756932415933 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1451432837542827795952697441014006886357405631445 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH4)) = N3.frac (1451432837542827795952697441014006886357405631445) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1451432837542827795952697441014006886357405631445 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1451432837542827795952697441014006886357405631445 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH4)) = q11EdgeS002G035082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P00AtanDown ^ 2) 3 2 q11EdgeS002G035082P00AtanH4 q11EdgeS002G035082P00AtanH3 q11EdgeS002G035082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3e95acb1d304d63a : q11EdgeS002G035082P00AtanH2 = N3.frac (12289645692132261640769338508049739127142181592171599478350682593951183207) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanH2_exact : hsum (-q11EdgeS002G035082P00AtanDown ^ 2) 2 4 = q11EdgeS002G035082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge8 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (-10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P00AtanH2 = N3.frac (12289645692132261640769338508049739127142181592171599478350682593951183207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e95acb1d304d63a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P00AtanH3 = N3.frac (1451432837542827795952697441014006886357405631445) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80bf5053ba55a6c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-10787100758855295991281 : Int) * (1451432837542827795952697441014006886357405631445 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-15656752263285733262748799430138096730041137191546645700112163019431045 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH3) = N3.frac (-15656752263285733262748799430138096730041137191546645700112163019431045) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-15656752263285733262748799430138096730041137191546645700112163019431045 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12289645692132261640769338508049739127142181592171599478350682593951183207 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH3)) = N3.frac (12289645692132261640769338508049739127142181592171599478350682593951183207) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12289645692132261640769338508049739127142181592171599478350682593951183207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12289645692132261640769338508049739127142181592171599478350682593951183207 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH3)) = q11EdgeS002G035082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P00AtanDown ^ 2) 2 3 q11EdgeS002G035082P00AtanH3 q11EdgeS002G035082P00AtanH2 q11EdgeS002G035082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f760fe687a052b67 : q11EdgeS002G035082P00AtanH1 = N3.frac (74361837318116864967197334348376491432266226084528375653656973158244732009856330129119011325925659) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanH1_exact : hsum (-q11EdgeS002G035082P00AtanDown ^ 2) 1 5 = q11EdgeS002G035082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge8 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (-10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P00AtanH1 = N3.frac (74361837318116864967197334348376491432266226084528375653656973158244732009856330129119011325925659) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f760fe687a052b67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P00AtanH2 = N3.frac (12289645692132261640769338508049739127142181592171599478350682593951183207) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e95acb1d304d63a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-10787100758855295991281 : Int) * (12289645692132261640769338508049739127142181592171599478350682593951183207 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-132569646371662638876141789185944192942810732651490431496494371844319464155363040561553905618167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH2) = N3.frac (-132569646371662638876141789185944192942810732651490431496494371844319464155363040561553905618167) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-132569646371662638876141789185944192942810732651490431496494371844319464155363040561553905618167 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74361837318116864967197334348376491432266226084528375653656973158244732009856330129119011325925659 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH2)) = N3.frac (74361837318116864967197334348376491432266226084528375653656973158244732009856330129119011325925659) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74361837318116864967197334348376491432266226084528375653656973158244732009856330129119011325925659 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74361837318116864967197334348376491432266226084528375653656973158244732009856330129119011325925659 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH2)) = q11EdgeS002G035082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P00AtanDown ^ 2) 1 4 q11EdgeS002G035082P00AtanH2 q11EdgeS002G035082P00AtanH1 q11EdgeS002G035082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_46fba5e2e7243ec4 : q11EdgeS002G035082P00AtanH0 = N3.frac (90111362855787089803762933275756324084063631090860565496275298999929548540655059472187825969376063802668017760816389541767) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanH0_exact : hsum (-q11EdgeS002G035082P00AtanDown ^ 2) 0 6 = q11EdgeS002G035082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge8 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (-10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P00AtanH0 = N3.frac (90111362855787089803762933275756324084063631090860565496275298999929548540655059472187825969376063802668017760816389541767) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46fba5e2e7243ec4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P00AtanH1 = N3.frac (74361837318116864967197334348376491432266226084528375653656973158244732009856330129119011325925659) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f760fe687a052b67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-10787100758855295991281 : Int) * (74361837318116864967197334348376491432266226084528375653656973158244732009856330129119011325925659 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-267382877254710834194237744349091517476071658162257452797778478993118229934382339849761395428760297588593258229772726393 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH1) = N3.frac (-267382877254710834194237744349091517476071658162257452797778478993118229934382339849761395428760297588593258229772726393) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-267382877254710834194237744349091517476071658162257452797778478993118229934382339849761395428760297588593258229772726393 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90111362855787089803762933275756324084063631090860565496275298999929548540655059472187825969376063802668017760816389541767 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH1)) = N3.frac (90111362855787089803762933275756324084063631090860565496275298999929548540655059472187825969376063802668017760816389541767) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90111362855787089803762933275756324084063631090860565496275298999929548540655059472187825969376063802668017760816389541767 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90111362855787089803762933275756324084063631090860565496275298999929548540655059472187825969376063802668017760816389541767 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P00AtanDown ^ 2)) * q11EdgeS002G035082P00AtanH1)) = q11EdgeS002G035082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P00AtanDown ^ 2) 0 5 q11EdgeS002G035082P00AtanH1 q11EdgeS002G035082P00AtanH0 q11EdgeS002G035082P00AtanH1_exact hBridge33
theorem q11EdgeS002G035082P00AtanP0_exact : (q11EdgeS002G035082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G035082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e576bace2866bd7 : q11EdgeS002G035082P00AtanP1 = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanP1_exact : (q11EdgeS002G035082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G035082P00AtanP1 = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e576bace2866bd7
  have hBridge2 : q11EdgeS002G035082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge10 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10787100758855295991281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P00AtanP0 * (q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10787100758855295991281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10787100758855295991281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P00AtanP0 * (q11EdgeS002G035082P00AtanDown ^ 2)) = q11EdgeS002G035082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00AtanDown ^ 2) 0 q11EdgeS002G035082P00AtanP0 q11EdgeS002G035082P00AtanP1 q11EdgeS002G035082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b5bef84b44a61420 : q11EdgeS002G035082P00AtanP2 = N3.frac (116361542781696502636454804214697348428020961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanP2_exact : (q11EdgeS002G035082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G035082P00AtanP2 = N3.frac (116361542781696502636454804214697348428020961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5bef84b44a61420
  have hBridge2 : q11EdgeS002G035082P00AtanP1 = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e576bace2866bd7
  have hBridge3 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge10 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10787100758855295991281 : Int) * (10787100758855295991281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (116361542781696502636454804214697348428020961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P00AtanP1 * (q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (116361542781696502636454804214697348428020961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116361542781696502636454804214697348428020961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (116361542781696502636454804214697348428020961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P00AtanP1 * (q11EdgeS002G035082P00AtanDown ^ 2)) = q11EdgeS002G035082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00AtanDown ^ 2) 1 q11EdgeS002G035082P00AtanP1 q11EdgeS002G035082P00AtanP2 q11EdgeS002G035082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_434e3c6365805b89 : q11EdgeS002G035082P00AtanP3 = N3.frac (1255203686442011333196108217382440803706859362216134872915541241041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanP3_exact : (q11EdgeS002G035082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G035082P00AtanP3 = N3.frac (1255203686442011333196108217382440803706859362216134872915541241041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_434e3c6365805b89
  have hBridge2 : q11EdgeS002G035082P00AtanP2 = N3.frac (116361542781696502636454804214697348428020961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5bef84b44a61420
  have hBridge3 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge10 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116361542781696502636454804214697348428020961 : Int) * (10787100758855295991281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1255203686442011333196108217382440803706859362216134872915541241041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P00AtanP2 * (q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (1255203686442011333196108217382440803706859362216134872915541241041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1255203686442011333196108217382440803706859362216134872915541241041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1255203686442011333196108217382440803706859362216134872915541241041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P00AtanP2 * (q11EdgeS002G035082P00AtanDown ^ 2)) = q11EdgeS002G035082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00AtanDown ^ 2) 2 q11EdgeS002G035082P00AtanP2 q11EdgeS002G035082P00AtanP3 q11EdgeS002G035082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cabec1ab9d92ff35 : q11EdgeS002G035082P00AtanP4 = N3.frac (13540008638536585456619315097525557729313856378250825665003373104316322613424799055363521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanP4_exact : (q11EdgeS002G035082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G035082P00AtanP4 = N3.frac (13540008638536585456619315097525557729313856378250825665003373104316322613424799055363521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cabec1ab9d92ff35
  have hBridge2 : q11EdgeS002G035082P00AtanP3 = N3.frac (1255203686442011333196108217382440803706859362216134872915541241041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_434e3c6365805b89
  have hBridge3 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge10 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1255203686442011333196108217382440803706859362216134872915541241041 : Int) * (10787100758855295991281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13540008638536585456619315097525557729313856378250825665003373104316322613424799055363521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P00AtanP3 * (q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (13540008638536585456619315097525557729313856378250825665003373104316322613424799055363521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13540008638536585456619315097525557729313856378250825665003373104316322613424799055363521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13540008638536585456619315097525557729313856378250825665003373104316322613424799055363521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P00AtanP3 * (q11EdgeS002G035082P00AtanDown ^ 2)) = q11EdgeS002G035082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00AtanDown ^ 2) 3 q11EdgeS002G035082P00AtanP3 q11EdgeS002G035082P00AtanP4 q11EdgeS002G035082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_50bbb977bd77e93a : q11EdgeS002G035082P00AtanP5 = N3.frac (146057437459665264100280442081262972835643670046058502508088644512133192764512114235547281411054293093501460401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanP5_exact : (q11EdgeS002G035082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G035082P00AtanP5 = N3.frac (146057437459665264100280442081262972835643670046058502508088644512133192764512114235547281411054293093501460401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_50bbb977bd77e93a
  have hBridge2 : q11EdgeS002G035082P00AtanP4 = N3.frac (13540008638536585456619315097525557729313856378250825665003373104316322613424799055363521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cabec1ab9d92ff35
  have hBridge3 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge10 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13540008638536585456619315097525557729313856378250825665003373104316322613424799055363521 : Int) * (10787100758855295991281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (146057437459665264100280442081262972835643670046058502508088644512133192764512114235547281411054293093501460401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P00AtanP4 * (q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (146057437459665264100280442081262972835643670046058502508088644512133192764512114235547281411054293093501460401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146057437459665264100280442081262972835643670046058502508088644512133192764512114235547281411054293093501460401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (146057437459665264100280442081262972835643670046058502508088644512133192764512114235547281411054293093501460401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P00AtanP4 * (q11EdgeS002G035082P00AtanDown ^ 2)) = q11EdgeS002G035082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00AtanDown ^ 2) 4 q11EdgeS002G035082P00AtanP4 q11EdgeS002G035082P00AtanP5 q11EdgeS002G035082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44cd3d0d3022bb84 : q11EdgeS002G035082P00AtanP6 = N3.frac (1575536294457615105558432409300458935172695963679642395579084412177598605795653322707881515397448598190076114408451127550894462763681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanP6_exact : (q11EdgeS002G035082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G035082P00AtanP6 = N3.frac (1575536294457615105558432409300458935172695963679642395579084412177598605795653322707881515397448598190076114408451127550894462763681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_44cd3d0d3022bb84
  have hBridge2 : q11EdgeS002G035082P00AtanP5 = N3.frac (146057437459665264100280442081262972835643670046058502508088644512133192764512114235547281411054293093501460401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_50bbb977bd77e93a
  have hBridge3 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103860968409 : Int) * (103860968409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10787100758855295991281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P00AtanDown ^ 2) = (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanDown) := pow_two q11EdgeS002G035082P00AtanDown
  have hBridge10 : (q11EdgeS002G035082P00AtanDown ^ 2) = N3.frac (10787100758855295991281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146057437459665264100280442081262972835643670046058502508088644512133192764512114235547281411054293093501460401 : Int) * (10787100758855295991281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1575536294457615105558432409300458935172695963679642395579084412177598605795653322707881515397448598190076114408451127550894462763681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P00AtanP5 * (q11EdgeS002G035082P00AtanDown ^ 2)) = N3.frac (1575536294457615105558432409300458935172695963679642395579084412177598605795653322707881515397448598190076114408451127550894462763681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1575536294457615105558432409300458935172695963679642395579084412177598605795653322707881515397448598190076114408451127550894462763681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1575536294457615105558432409300458935172695963679642395579084412177598605795653322707881515397448598190076114408451127550894462763681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P00AtanP5 * (q11EdgeS002G035082P00AtanDown ^ 2)) = q11EdgeS002G035082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P00AtanDown ^ 2) 5 q11EdgeS002G035082P00AtanP5 q11EdgeS002G035082P00AtanP6 q11EdgeS002G035082P00AtanP5_exact hBridge19
def q11EdgeS002G035082P00AtanSeries : QI := ⟨((147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949 : Rat) / (455 * 2 ^ 520)), ((147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G035082P00AtanShifted : QI := ⟨((147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949 : Rat) / (455 * 2 ^ 520)), ((147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G035082P00AtanPositive : QI := ⟨((43985186457274539911660296806044468620581870992753302251561559692941996140737109157713320046753382341539439208649796270649125491589942182868115829622097531479757950894624993 : Rat) / (8678436279296875 * 2 ^ 520)), ((43985186457301850286282143891493228601332172678061731188717618215129629316883298825591378107663678258624928884172517242100686966971505773423399907268471060140471203099160351 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G035082P00AtanValue : QI := ⟨((1623555127407 : Rat) / 1099511627776), ((1623555127409 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7a9ea37a1cbf5c5f : q11EdgeS002G035082P00AtanSeries.lo = N3.frac (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a848df2806c61ab1 : q11EdgeS002G035082P00AtanSeries.hi = N3.frac (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanSeries_exact : atser q11EdgeS002G035082P00AtanRatio = q11EdgeS002G035082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082P00AtanRatio q11EdgeS002G035082P00AtanDown q11EdgeS002G035082P00AtanUp q11EdgeS002G035082P00AtanH0 q11EdgeS002G035082P00AtanP6 q11EdgeS002G035082P00AtanSeries
    q11EdgeS002G035082P00AtanDown_exact q11EdgeS002G035082P00AtanUp_exact q11EdgeS002G035082P00AtanH0_exact q11EdgeS002G035082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P00AtanDown = N3.frac (103860968409) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082P00AtanUp = N3.frac (51930484205) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G035082P00AtanH0 = N3.frac (90111362855787089803762933275756324084063631090860565496275298999929548540655059472187825969376063802668017760816389541767) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46fba5e2e7243ec4
  have hBridge7 : q11EdgeS002G035082P00AtanP6 = N3.frac (1575536294457615105558432409300458935172695963679642395579084412177598605795653322707881515397448598190076114408451127550894462763681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_44cd3d0d3022bb84
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (103860968409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103860968409 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (103860968409 : Int) * (90111362855787089803762933275756324084063631090860565496275298999929548540655059472187825969376063802668017760816389541767 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (9359053410856838956938668022278502461276898649073699401632524236598712134206607184006916007119757164049671402570801952246900373038703 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanH0) = N3.frac (9359053410856838956938668022278502461276898649073699401632524236598712134206607184006916007119757164049671402570801952246900373038703) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (103860968409 : Int) * (1575536294457615105558432409300458935172695963679642395579084412177598605795653322707881515397448598190076114408451127550894462763681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (163636725305895284267885548765916723255173154443093150243656367394321903694024794059279164406009455935820829895881612281183879336791699173553529 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanP6) = N3.frac (163636725305895284267885548765916723255173154443093150243656367394321903694024794059279164406009455935820829895881612281183879336791699173553529) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (163636725305895284267885548765916723255173154443093150243656367394321903694024794059279164406009455935820829895881612281183879336791699173553529 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (163636725305895284267885548765916723255173154443093150243656367394321903694024794059279164406009455935820829895881612281183879336791699173553529 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanP6) / (13 : Rat)) = N3.frac (163636725305895284267885548765916723255173154443093150243656367394321903694024794059279164406009455935820829895881612281183879336791699173553529) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((9359053410856838956938668022278502461276898649073699401632524236598712134206607184006916007119757164049671402570801952246900373038703 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (163636725305895284267885548765916723255173154443093150243656367394321903694024794059279164406009455935820829895881612281183879336791699173553529 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanH0) - ((q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanP6) / (13 : Rat))) = N3.frac (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((9359053410856838956938668022278502461276898649073699401632524236598712134206607184006916007119757164049671402570801952246900373038703 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (163636725305895284267885548765916723255173154443093150243656367394321903694024794059279164406009455935820829895881612281183879336791699173553529 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (147087217101989259707669596969430475469240598527180036815360094971088847740738941603009982496364667955659083952232002286710738890879895471445329875250989059979 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanH0) + ((q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanP6) / (13 : Rat))) = N3.frac (147087217101989259707669596969430475469240598527180036815360094971088847740738941603009982496364667955659083952232002286710738890879895471445329875250989059979) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51930484205 : Int) * 1099511627776 - (103860968409 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G035082P00AtanUp - q11EdgeS002G035082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((147087217101989259707669596969430475469240598527180036815360094971088847740738941603009982496364667955659083952232002286710738890879895471445329875250989059979 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanH0) + ((q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P00AtanUp - q11EdgeS002G035082P00AtanDown)) = N3.frac (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082P00AtanSeries.lo = N3.frac (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a9ea37a1cbf5c5f
  have hBridge52 : q11EdgeS002G035082P00AtanSeries.hi = N3.frac (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a848df2806c61ab1
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanH0) - ((q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanP6) / (13 : Rat))) = q11EdgeS002G035082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanH0) + ((q11EdgeS002G035082P00AtanDown * q11EdgeS002G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P00AtanUp - q11EdgeS002G035082P00AtanDown)) = q11EdgeS002G035082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_844ad4743d5913b2 : q11EdgeS002G035082P00AtanShifted.lo = N3.frac (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edd20d81a7a0bf11 : q11EdgeS002G035082P00AtanShifted.hi = N3.frac (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanShifted_exact : atanS q11EdgeS002G035082P00AtanReduced = q11EdgeS002G035082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082P00AtanReduced q11EdgeS002G035082P00AtanRatio q11EdgeS002G035082P00AtanIndex q11EdgeS002G035082P00AtanSeries q11EdgeS002G035082P00AtanShifted
    q11EdgeS002G035082P00AtanIndex_exact q11EdgeS002G035082P00AtanRatio_exact q11EdgeS002G035082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P00AtanSeries.lo = N3.frac (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a9ea37a1cbf5c5f
  have hBridge5 : q11EdgeS002G035082P00AtanSeries.hi = N3.frac (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a848df2806c61ab1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G035082P00AtanSeries.lo) = N3.frac (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G035082P00AtanSeries.hi) = N3.frac (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G035082P00AtanShifted.lo = N3.frac (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_844ad4743d5913b2
  have hBridge17 : q11EdgeS002G035082P00AtanShifted.hi = N3.frac (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edd20d81a7a0bf11
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G035082P00AtanSeries.lo) = q11EdgeS002G035082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G035082P00AtanSeries.hi) = q11EdgeS002G035082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G035082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_009791d39f93e846 : q11EdgeS002G035082P00AtanPositive.lo = N3.frac (43985186457274539911660296806044468620581870992753302251561559692941996140737109157713320046753382341539439208649796270649125491589942182868115829622097531479757950894624993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_776d6aba0ec7cc7d : q11EdgeS002G035082P00AtanPositive.hi = N3.frac (43985186457301850286282143891493228601332172678061731188717618215129629316883298825591378107663678258624928884172517242100686966971505773423399907268471060140471203099160351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P00AtanPositive_exact : atanP q11EdgeS002G035082P00AtanMagnitude = q11EdgeS002G035082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082P00AtanMagnitude q11EdgeS002G035082P00AtanReduced q11EdgeS002G035082P00AtanShifted q11EdgeS002G035082P00AtanPositive
    q11EdgeS002G035082P00AtanReduced_exact q11EdgeS002G035082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P00AtanMagnitude = N3.frac (1196246019670889066839) (112998595850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (112998595850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112998595849999999999 rfl
  have hInt7 : (1 : Int) * 112998595850000000000 < (1196246019670889066839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083247423820889066838 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082P00AtanShifted.lo = N3.frac (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_844ad4743d5913b2
  have hBridge24 : q11EdgeS002G035082P00AtanShifted.hi = N3.frac (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edd20d81a7a0bf11
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (147087217103409655298063373434709102208796489196295648970272656844729764157368485744172975853519407232552972799109723540370978904297324300379406045065351090059 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43985186457274539911660296806044468620581870992753302251561559692941996140737109157713320046753382341539439208649796270649125491589942182868115829622097531479757950894624993 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P00AtanShifted.hi) = N3.frac (43985186457274539911660296806044468620581870992753302251561559692941996140737109157713320046753382341539439208649796270649125491589942182868115829622097531479757950894624993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (147087217101977805136898184299531723480826984356552174694549078450571791795021339069751400760780518414150663290316494828618027178020212599891754456308840312949 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43985186457301850286282143891493228601332172678061731188717618215129629316883298825591378107663678258624928884172517242100686966971505773423399907268471060140471203099160351 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P00AtanShifted.lo) = N3.frac (43985186457301850286282143891493228601332172678061731188717618215129629316883298825591378107663678258624928884172517242100686966971505773423399907268471060140471203099160351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082P00AtanPositive.lo = N3.frac (43985186457274539911660296806044468620581870992753302251561559692941996140737109157713320046753382341539439208649796270649125491589942182868115829622097531479757950894624993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_009791d39f93e846
  have hBridge46 : q11EdgeS002G035082P00AtanPositive.hi = N3.frac (43985186457301850286282143891493228601332172678061731188717618215129629316883298825591378107663678258624928884172517242100686966971505773423399907268471060140471203099160351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_776d6aba0ec7cc7d
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (43985186457274539911660296806044468620581870992753302251561559692941996140737109157713320046753382341539439208649796270649125491589942182868115829622097531479757950894624993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43985186457274539911660296806044468620581870992753302251561559692941996140737109157713320046753382341539439208649796270649125491589942182868115829622097531479757950894624993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P00AtanShifted.hi) = q11EdgeS002G035082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (43985186457301850286282143891493228601332172678061731188717618215129629316883298825591378107663678258624928884172517242100686966971505773423399907268471060140471203099160351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43985186457301850286282143891493228601332172678061731188717618215129629316883298825591378107663678258624928884172517242100686966971505773423399907268471060140471203099160351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P00AtanShifted.lo) = q11EdgeS002G035082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082P00AtanValue_exact : atanI q11EdgeS002G035082P00AtanArgument = q11EdgeS002G035082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082P00AtanArgument q11EdgeS002G035082P00AtanMagnitude q11EdgeS002G035082P00AtanPositive q11EdgeS002G035082P00AtanValue
    q11EdgeS002G035082P00AtanMagnitude_exact q11EdgeS002G035082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P00AtanArgument = N3.frac (1196246019670889066839) (112998595850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (112998595850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112998595849999999999 rfl
  have hInt7 : (0 : Int) * 112998595850000000000 ≤ (1196246019670889066839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196246019670889066839 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P00AtanPositive.lo = N3.frac (43985186457274539911660296806044468620581870992753302251561559692941996140737109157713320046753382341539439208649796270649125491589942182868115829622097531479757950894624993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_009791d39f93e846
  have hBridge10 : q11EdgeS002G035082P00AtanPositive.hi = N3.frac (43985186457301850286282143891493228601332172678061731188717618215129629316883298825591378107663678258624928884172517242100686966971505773423399907268471060140471203099160351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_776d6aba0ec7cc7d
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1623555127407 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (43985186457274539911660296806044468620581870992753302251561559692941996140737109157713320046753382341539439208649796270649125491589942182868115829622097531479757950894624993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21950129454688161834376196708685593402453406679239503330146163354787915582673672856382453230556282801895739552711442202402054846163355920151832814124975382627401502522605568 rfl
  have hInt13 : (43985186457274539911660296806044468620581870992753302251561559692941996140737109157713320046753382341539439208649796270649125491589942182868115829622097531479757950894624993 : Int) * 1099511627776 < ((1623555127407 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7837725077166729182743829532445558882718035939752386254151788094886901964608865593055304609609445028177329272849354443781822188404201156633456786938346217372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G035082P00AtanPositive.lo) = N3.frac (1623555127407) 1099511627776 := root129_rdn_cert (1623555127407 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1623555127409 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (43985186457301850286282143891493228601332172678061731188717618215129629316883298825591378107663678258624928884172517242100686966971505773423399907268471060140471203099160351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22190349378472720190783620343045072933828769365927127616689777906391034304027572832262315502904037855851669720509028889933311963091374774425476614119470935210893466849509375 rfl
  have hInt17 : (43985186457301850286282143891493228601332172678061731188717618215129629316883298825591378107663678258624928884172517242100686966971505773423399907268471060140471203099160351 : Int) * 1099511627776 ≤ (1623555127409 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7597505153382170826336405898086079351342673253064761967608173543283783243254965617175442337261689974221399105051767756250565071476182302359812986943850664789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G035082P00AtanPositive.hi) = N3.frac (1623555127409) 1099511627776 := root129_rup_cert (1623555127409 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082P00AtanValue.lo = N3.frac (1623555127407) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G035082P00AtanValue.hi = N3.frac (1623555127409) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1623555127407 : Int) * 1099511627776 = (1623555127407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082P00AtanPositive.lo) = q11EdgeS002G035082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1623555127409 : Int) * 1099511627776 = (1623555127409 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082P00AtanPositive.hi) = q11EdgeS002G035082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082P00 : EV := ⟨⟨((-113877413009 : Rat) / 549755813888), ((-227754826015 : Rat) / 1099511627776)⟩, ⟨((1679083212983 : Rat) / 2199023255552), ((1679083212985 : Rat) / 2199023255552)⟩, ⟨((1623555127407 : Rat) / 1099511627776), ((1623555127409 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G035082P00AtU_exact : edge q11EdgeS002G035082P00U q11EdgeS002G035082Y = q11EdgeS002G035082P00 := by
  refine q11Edge082_exact q11EdgeS002G035082P00U q11EdgeS002G035082Y q11EdgeS002G035082P00LogArgument q11EdgeS002G035082P00AtanArgument q11EdgeS002G035082P00LogValue q11EdgeS002G035082P00AtanValue q11EdgeS002G035082P00
    q11EdgeS002G035082P00LogArgument_exact q11EdgeS002G035082P00AtanArgument_exact q11EdgeS002G035082P00LogValue_exact q11EdgeS002G035082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P00U = N3.frac (10766214177038001601551) (5039444834987502245000) := rfl
  have hBridge5 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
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
  have hInt17 : 0 < (5039444834987502245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5039444834987502244999 rfl
  have hInt18 : (0 : Int) * 5039444834987502245000 ≤ (10766214177038001601551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10766214177038001601551 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082P00LogValue.lo = N3.frac (1679083212983) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G035082P00LogValue.hi = N3.frac (1679083212985) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1679083212983 : Int) * (2199023255552 : Int) = (1679083212983 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.lo) = N3.frac (1679083212983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1679083212985 : Int) * (2199023255552 : Int) = (1679083212985 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.hi) = N3.frac (1679083212985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082P00AtanValue.lo = N3.frac (1623555127407) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G035082P00AtanValue.hi = N3.frac (1623555127409) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1679083212983 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-519940042569 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.lo) - (1 : Rat)) = N3.frac (-519940042569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10766214177038001601551 : Int) * (-519940042569 : Int) * (11081856387208928620032808714240000 : Int) = (-5597785857516109855041117116424519 : Int) * 5039444834987502245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5597785857516109855041117116424519) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (1623555127407 : Int) * (8657700302506975484400631808 : Int) = (2579898511153952598669609375 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082P00AtanValue.lo) = N3.frac (2579898511153952598669609375) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5597785857516109855041117116424519 : Int) * 8657700302506975484400631808 + (2579898511153952598669609375 : Int) * 11081856387208928620032808714240000) * (11081856387208928620032808714240000 : Int) = (-2295515763239050528744017116424519 : Int) * 11081856387208928620032808714240000 * 8657700302506975484400631808 := rfl
  have hBridge57 : ((q11EdgeS002G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P00AtanValue.lo)) = N3.frac (-2295515763239050528744017116424519) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1679083212985 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-519940042567 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.hi) - (1 : Rat)) = N3.frac (-519940042567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10766214177038001601551 : Int) * (-519940042567 : Int) * (11081856387208928620032808714240000 : Int) = (-5597785857494577426687041113221417 : Int) * 5039444834987502245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5597785857494577426687041113221417) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (1623555127409 : Int) * (8657700302506975484400631808 : Int) = (2579898511157130684177890625 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082P00AtanValue.hi) = N3.frac (2579898511157130684177890625) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11081856387208928620032808714240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5597785857494577426687041113221417 : Int) * 8657700302506975484400631808 + (2579898511157130684177890625 : Int) * 11081856387208928620032808714240000) * (11081856387208928620032808714240000 : Int) = (-2295515763213450150939341113221417 : Int) * 11081856387208928620032808714240000 * 8657700302506975484400631808 := rfl
  have hBridge77 : ((q11EdgeS002G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P00AtanValue.hi)) = N3.frac (-2295515763213450150939341113221417) (11081856387208928620032808714240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11081856387208928620032808714240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-227754826018 : Int) * 11081856387208928620032808714240000 ≤ (-2295515763239050528744017116424519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796109403705441662476888368480256 rfl
  have hInt80 : (-2295515763239050528744017116424519 : Int) * 1099511627776 < ((-227754826018 : Int)+1) * 11081856387208928620032808714240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10285746983503486957555920345759743 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P00AtanValue.lo))) = N3.frac (-227754826018) 1099511627776 := root129_rdn_cert (-227754826018 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11081856387208928620032808714240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-227754826015 : Int)-1) * 11081856387208928620032808714240000 < (-2295515763213450150939341113221417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6780309700987478088539740892561407 rfl
  have hInt84 : (-2295515763213450150939341113221417 : Int) * 1099511627776 ≤ (-227754826015 : Int) * 11081856387208928620032808714240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4301546686221450531493067821678592 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P00AtanValue.hi))) = N3.frac (-227754826015) 1099511627776 := root129_rup_cert (-227754826015 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082P00.g.lo = N3.frac (-113877413009) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-227754826018 : Int) * 549755813888 = (-113877413009 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P00AtanValue.lo))) = q11EdgeS002G035082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082P00.g.hi = N3.frac (-227754826015) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-227754826015 : Int) * 1099511627776 = (-227754826015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P00AtanValue.hi))) = q11EdgeS002G035082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082P00.l.lo = N3.frac (1679083212983) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1679083212983 : Int) * 2199023255552 = (1679083212983 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.lo) = q11EdgeS002G035082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082P00.l.hi = N3.frac (1679083212985) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1679083212985 : Int) * 2199023255552 = (1679083212985 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P00LogValue.hi) = q11EdgeS002G035082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082P00.a.lo = N3.frac (1623555127407) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1623555127407 : Int) * 1099511627776 = (1623555127407 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G035082P00AtanValue.lo = q11EdgeS002G035082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082P00.a.hi = N3.frac (1623555127409) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1623555127409 : Int) * 1099511627776 = (1623555127409 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G035082P00AtanValue.hi = q11EdgeS002G035082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082P00_exact : edge (q11EdgeS002G035082X - pinnedEdge 0) q11EdgeS002G035082Y = q11EdgeS002G035082P00 := by
  rw [q11EdgeS002G035082P00U_exact]
  exact q11EdgeS002G035082P00AtU_exact

end Li2Lean.P0.Q11Data
end
