/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G023.Coordinates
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
def q11EdgeS002G023082F00U : Rat := ((14543068215115852460709 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082F00LogArgument : Rat := ((212330490440688542580649110321522330388782681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082F00AtanArgument : Rat := ((4847689405038617486903 : Rat) / 303618424850000000000)
theorem q11EdgeS002G023082F00U_exact : q11EdgeS002G023082X + frequencyEdge 0 = q11EdgeS002G023082F00U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 2 + (1 : Int) * 5031641552646805205000) * (5031641552646805205000 : Int) = (14543068215115852460709 : Int) * 5031641552646805205000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G023082X + frequencyEdge 0) = N3.frac (14543068215115852460709) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082F00U = N3.frac (14543068215115852460709) (5031641552646805205000) := rfl
  have hInt9 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14543068215115852460709 : Int) * 5031641552646805205000 = (14543068215115852460709 : Int) * 5031641552646805205000 := rfl
  have hBridge12 : (q11EdgeS002G023082X + frequencyEdge 0) = q11EdgeS002G023082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082F00LogArgument_exact : q11EdgeS002G023082F00U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082F00LogArgument := by
  have hBridge1 : q11EdgeS002G023082F00U = N3.frac (14543068215115852460709) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14543068215115852460709 : Int) * (14543068215115852460709 : Int) * (25317416714321952595474113293215092025000000 : Int) = (211500833109512986702946610321522330388782681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082F00U * q11EdgeS002G023082F00U) = N3.frac (211500833109512986702946610321522330388782681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00U ^ 2) = (q11EdgeS002G023082F00U * q11EdgeS002G023082F00U) := pow_two q11EdgeS002G023082F00U
  have hBridge8 : (q11EdgeS002G023082F00U ^ 2) = N3.frac (211500833109512986702946610321522330388782681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt10 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182171054910000000 : Int) * (182171054910000000 : Int) * (1012696668572878103818964531728603681 : Int) = (33186293247022235108100000000000000 : Int) * 1006328310529361041 * 1006328310529361041 := rfl
  have hBridge14 : (q11EdgeS002G023082Y * q11EdgeS002G023082Y) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G023082Y ^ 2) = (q11EdgeS002G023082Y * q11EdgeS002G023082Y) := pow_two q11EdgeS002G023082Y
  have hBridge16 : (q11EdgeS002G023082Y ^ 2) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := hBridge15.trans hBridge14
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211500833109512986702946610321522330388782681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (212330490440688542580649110321522330388782681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082F00U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (212330490440688542580649110321522330388782681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082F00LogArgument = N3.frac (212330490440688542580649110321522330388782681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212330490440688542580649110321522330388782681 : Int) * 25317416714321952595474113293215092025000000 = (212330490440688542580649110321522330388782681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082F00U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082F00AtanArgument_exact : q11EdgeS002G023082F00U / q11EdgeS002G023082Y = q11EdgeS002G023082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G023082F00U = N3.frac (14543068215115852460709) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14543068215115852460709 : Int) * 1006328310529361041 * (303618424850000000000 : Int) = (4847689405038617486903 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082F00U / q11EdgeS002G023082Y) = N3.frac (4847689405038617486903) (303618424850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082F00AtanArgument = N3.frac (4847689405038617486903) (303618424850000000000) := rfl
  have hInt10 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4847689405038617486903 : Int) * 303618424850000000000 = (4847689405038617486903 : Int) * 303618424850000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082F00U / q11EdgeS002G023082Y) = q11EdgeS002G023082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082F00LogK : Int := 3
def q11EdgeS002G023082F00LogDown : Rat := ((1152664220273 : Rat) / 1099511627776)
def q11EdgeS002G023082F00LogUp : Rat := ((576332110137 : Rat) / 549755813888)
def q11EdgeS002G023082F00LogY : Rat := ((53152592497 : Rat) / 2252175848049)
theorem q11EdgeS002G023082F00LogK_exact : logRed q11EdgeS002G023082F00LogArgument = q11EdgeS002G023082F00LogK := by
  have hBridge1 : q11EdgeS002G023082F00LogArgument = N3.frac (212330490440688542580649110321522330388782681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5909999125497876304666532782437019953672279 : Int) * 212330490440688542580649110321522330388782681 + (49565602485467178878279047955528655851356417 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082F00LogArgument.num = (212330490440688542580649110321522330388782681 : Int) ∧ q11EdgeS002G023082F00LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (-5909999125497876304666532782437019953672279) (49565602485467178878279047955528655851356417) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212330490440688542580649110321522330388782681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212330490440688542580649110321522330388782681 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212330490440688542580649110321522330388782681 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25317416714321952595474113293215092025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25317416714321952595474113293215092025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25317416714321952595474113293215092025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202539333714575620763792906345720736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212330490440688542580649110321522330388782681 : Int) * 1 * (202539333714575620763792906345720736200000000 : Int) = (212330490440688542580649110321522330388782681 : Int) * 25317416714321952595474113293215092025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082F00LogArgument / pow2z (3 : Int)) = N3.frac (212330490440688542580649110321522330388782681) (202539333714575620763792906345720736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (202539333714575620763792906345720736200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202539333714575620763792906345720736199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212330490440688542580649110321522330388782681 : Int) * 3 ≤ (4 : Int) * 202539333714575620763792906345720736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173165863536236855313224294418315953633651957 rfl
  have hBridge42 : (q11EdgeS002G023082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (202539333714575620763792906345720736200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202539333714575620763792906345720736199999999 rfl
  have hInt45 : (2 : Int) * 202539333714575620763792906345720736200000000 ≤ (212330490440688542580649110321522330388782681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231912803892914386214361518273125518766348043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G023082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G023082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212330490440688542580649110321522330388782681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G023082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G023082F00LogDown_exact : rdn (q11EdgeS002G023082F00LogArgument / pow2z q11EdgeS002G023082F00LogK) = q11EdgeS002G023082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G023082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F00LogArgument = N3.frac (212330490440688542580649110321522330388782681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202539333714575620763792906345720736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212330490440688542580649110321522330388782681 : Int) * 1 * (202539333714575620763792906345720736200000000 : Int) = (212330490440688542580649110321522330388782681 : Int) * 25317416714321952595474113293215092025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F00LogArgument / pow2z q11EdgeS002G023082F00LogK) = N3.frac (212330490440688542580649110321522330388782681) (202539333714575620763792906345720736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202539333714575620763792906345720736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1152664220273 : Int) * 202539333714575620763792906345720736200000000 ≤ (212330490440688542580649110321522330388782681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193618392290291945264514049922791534827347456 rfl
  have hInt18 : (212330490440688542580649110321522330388782681 : Int) * 1099511627776 < ((1152664220273 : Int)+1) * 202539333714575620763792906345720736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8920941424283675499278856422929201372652543 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082F00LogArgument / pow2z q11EdgeS002G023082F00LogK)) = N3.frac (1152664220273) 1099511627776 := root129_rdn_cert (1152664220273 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082F00LogDown = N3.frac (1152664220273) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152664220273 : Int) * 1099511627776 = (1152664220273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082F00LogArgument / pow2z q11EdgeS002G023082F00LogK)) = q11EdgeS002G023082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082F00LogUp_exact : rup (q11EdgeS002G023082F00LogArgument / pow2z q11EdgeS002G023082F00LogK) = q11EdgeS002G023082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G023082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G023082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F00LogArgument = N3.frac (212330490440688542580649110321522330388782681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202539333714575620763792906345720736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212330490440688542580649110321522330388782681 : Int) * 1 * (202539333714575620763792906345720736200000000 : Int) = (212330490440688542580649110321522330388782681 : Int) * 25317416714321952595474113293215092025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F00LogArgument / pow2z q11EdgeS002G023082F00LogK) = N3.frac (212330490440688542580649110321522330388782681) (202539333714575620763792906345720736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202539333714575620763792906345720736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1152664220274 : Int)-1) * 202539333714575620763792906345720736200000000 < (212330490440688542580649110321522330388782681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193618392290291945264514049922791534827347455 rfl
  have hInt18 : (212330490440688542580649110321522330388782681 : Int) * 1099511627776 ≤ (1152664220274 : Int) * 202539333714575620763792906345720736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8920941424283675499278856422929201372652544 rfl
  have hBridge19 : (rup (q11EdgeS002G023082F00LogArgument / pow2z q11EdgeS002G023082F00LogK)) = N3.frac (1152664220274) 1099511627776 := root129_rup_cert (1152664220274 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082F00LogUp = N3.frac (576332110137) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152664220274 : Int) * 549755813888 = (576332110137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082F00LogArgument / pow2z q11EdgeS002G023082F00LogK)) = q11EdgeS002G023082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082F00LogY_exact : logCoordinate q11EdgeS002G023082F00LogDown = q11EdgeS002G023082F00LogY := by
  have hBridge1 : q11EdgeS002G023082F00LogDown = N3.frac (1152664220273) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1152664220273 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (53152592497 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082F00LogDown - (1 : Rat)) = N3.frac (53152592497) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1152664220273 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2252175848049 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082F00LogDown + (1 : Rat)) = N3.frac (2252175848049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53152592497 : Int) * 1099511627776 * (2252175848049 : Int) = (53152592497 : Int) * 1099511627776 * (2252175848049 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082F00LogDown - (1 : Rat)) / (q11EdgeS002G023082F00LogDown + (1 : Rat))) = N3.frac (53152592497) (2252175848049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082F00LogDown = ((q11EdgeS002G023082F00LogDown - (1 : Rat)) / (q11EdgeS002G023082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082F00LogDown = N3.frac (53152592497) (2252175848049) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt23 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53152592497 : Int) * 2252175848049 = (53152592497 : Int) * 2252175848049 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082F00LogDown = q11EdgeS002G023082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082F00LogH0 : Rat := ((430966085279107936026079586212420723465374756118174074640323335732065827596806820901041206536887161120928280668637235082186884 : Rat) / 430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795)
def q11EdgeS002G023082F00LogH1 : Rat := ((28325772713309977055622330272297231117580035565888048392071321014666262876021751520054923851803276121 : Rat) / 84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795)
def q11EdgeS002G023082F00LogH2 : Rat := ((3350858392783682641950081889958294732530038325713492797273764767687853309984 : Rat) / 16747626080457414250947385201907632580198314503323299722886030778679502230795)
def q11EdgeS002G023082F00LogH3 : Rat := ((94377572837725249712986010549337281764462721833085 : Rat) / 660356805423066450133322223200389655406932942768559)
def q11EdgeS002G023082F00LogH4 : Rat := ((2067432716247774999052796 : Rat) / 18598418851962518569390137)
def q11EdgeS002G023082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082F00LogP1 : Rat := ((2825198089152140695009 : Rat) / 5072296050535232337106401)
def q11EdgeS002G023082F00LogP2 : Rat := ((7981744242948907122620264066679821557510081 : Rat) / 25728187224275316238960606098716480080789595172801)
def q11EdgeS002G023082F00LogP3 : Rat := ((22550008583280352243971589991171637799430261210270893586863885729 : Rat) / 130500982445122708448940663910968565559986866259662075762748291781918199201)
def q11EdgeS002G023082F00LogP4 : Rat := ((63708241159848022489234586060841808413658180409042291018687232704154124368492416626561 : Rat) / 661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601)
def q11EdgeS002G023082F00LogP5 : Rat := ((179988401188046392754874834018122727005308109082501898241767035188131248717738030227228223329039977749534049 : Rat) / 3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001)
def q11EdgeS002G023082F00LogP6 : Rat := ((508502887106017558904723925998854559123185870424133855199508111915768391204324830648417116301230115435526525782792366940769861441 : Rat) / 17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401)
theorem q11EdgeS002G023082F00LogH6_exact : hsum (q11EdgeS002G023082F00LogY ^ 2) 6 0 = q11EdgeS002G023082F00LogH6 := by
  have hBridge1 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt2 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge6 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge8 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082F00LogH5_exact : hsum (q11EdgeS002G023082F00LogY ^ 2) 5 1 = q11EdgeS002G023082F00LogH5 := by
  have hBridge1 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt2 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge6 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge8 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2825198089152140695009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5072296050535232337106401 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH6)) = q11EdgeS002G023082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 5 0 q11EdgeS002G023082F00LogH6 q11EdgeS002G023082F00LogH5 q11EdgeS002G023082F00LogH6_exact hBridge32
theorem q11EdgeS002G023082F00LogH4_exact : hsum (q11EdgeS002G023082F00LogY ^ 2) 4 2 = q11EdgeS002G023082F00LogH4 := by
  have hBridge1 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt2 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge6 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge8 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F00LogH4 = N3.frac (2067432716247774999052796) (18598418851962518569390137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55795256555887555708170411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2825198089152140695009 : Int) * (1 : Int) * (55795256555887555708170411 : Int) = (2825198089152140695009 : Int) * 5072296050535232337106401 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH5) = N3.frac (2825198089152140695009) (55795256555887555708170411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55795256555887555708170411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18598418851962518569390137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55795256555887555708170411 + (2825198089152140695009 : Int) * 9) * (18598418851962518569390137 : Int) = (2067432716247774999052796 : Int) * 9 * 55795256555887555708170411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH5)) = N3.frac (2067432716247774999052796) (18598418851962518569390137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18598418851962518569390137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18598418851962518569390137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2067432716247774999052796 : Int) * 18598418851962518569390137 = (2067432716247774999052796 : Int) * 18598418851962518569390137 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH5)) = q11EdgeS002G023082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 4 1 q11EdgeS002G023082F00LogH5 q11EdgeS002G023082F00LogH4 q11EdgeS002G023082F00LogH5_exact hBridge32
theorem q11EdgeS002G023082F00LogH3_exact : hsum (q11EdgeS002G023082F00LogY ^ 2) 3 3 = q11EdgeS002G023082F00LogH3 := by
  have hBridge1 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt2 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge6 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge8 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F00LogH3 = N3.frac (94377572837725249712986010549337281764462721833085) (660356805423066450133322223200389655406932942768559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F00LogH4 = N3.frac (2067432716247774999052796) (18598418851962518569390137) := rfl
  have hInt19 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18598418851962518569390137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94336686489009492876188889028627093629561848966937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2825198089152140695009 : Int) * (2067432716247774999052796 : Int) * (94336686489009492876188889028627093629561848966937 : Int) = (5840906959393833828160217244312590700124695164 : Int) * 5072296050535232337106401 * 18598418851962518569390137 := rfl
  have hBridge23 : ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH4) = N3.frac (5840906959393833828160217244312590700124695164) (94336686489009492876188889028627093629561848966937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94336686489009492876188889028627093629561848966937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (660356805423066450133322223200389655406932942768559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94336686489009492876188889028627093629561848966937 + (5840906959393833828160217244312590700124695164 : Int) * 7) * (660356805423066450133322223200389655406932942768559 : Int) = (94377572837725249712986010549337281764462721833085 : Int) * 7 * 94336686489009492876188889028627093629561848966937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH4)) = N3.frac (94377572837725249712986010549337281764462721833085) (660356805423066450133322223200389655406932942768559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (660356805423066450133322223200389655406932942768559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (660356805423066450133322223200389655406932942768559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94377572837725249712986010549337281764462721833085 : Int) * 660356805423066450133322223200389655406932942768559 = (94377572837725249712986010549337281764462721833085 : Int) * 660356805423066450133322223200389655406932942768559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH4)) = q11EdgeS002G023082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 3 2 q11EdgeS002G023082F00LogH4 q11EdgeS002G023082F00LogH3 q11EdgeS002G023082F00LogH4_exact hBridge32
theorem q11EdgeS002G023082F00LogH2_exact : hsum (q11EdgeS002G023082F00LogY ^ 2) 2 4 = q11EdgeS002G023082F00LogH2 := by
  have hBridge1 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt2 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge6 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge8 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F00LogH2 = N3.frac (3350858392783682641950081889958294732530038325713492797273764767687853309984) (16747626080457414250947385201907632580198314503323299722886030778679502230795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F00LogH3 = N3.frac (94377572837725249712986010549337281764462721833085) (660356805423066450133322223200389655406932942768559) := rfl
  have hInt19 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (660356805423066450133322223200389655406932942768559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3349525216091482850189477040381526516039662900664659944577206155735900446159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2825198089152140695009 : Int) * (94377572837725249712986010549337281764462721833085 : Int) * (3349525216091482850189477040381526516039662900664659944577206155735900446159 : Int) = (266635338439958352120969915353643298075085009766570539311722390390572765 : Int) * 5072296050535232337106401 * 660356805423066450133322223200389655406932942768559 := rfl
  have hBridge23 : ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH3) = N3.frac (266635338439958352120969915353643298075085009766570539311722390390572765) (3349525216091482850189477040381526516039662900664659944577206155735900446159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3349525216091482850189477040381526516039662900664659944577206155735900446159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16747626080457414250947385201907632580198314503323299722886030778679502230795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3349525216091482850189477040381526516039662900664659944577206155735900446159 + (266635338439958352120969915353643298075085009766570539311722390390572765 : Int) * 5) * (16747626080457414250947385201907632580198314503323299722886030778679502230795 : Int) = (3350858392783682641950081889958294732530038325713492797273764767687853309984 : Int) * 5 * 3349525216091482850189477040381526516039662900664659944577206155735900446159 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH3)) = N3.frac (3350858392783682641950081889958294732530038325713492797273764767687853309984) (16747626080457414250947385201907632580198314503323299722886030778679502230795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16747626080457414250947385201907632580198314503323299722886030778679502230795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16747626080457414250947385201907632580198314503323299722886030778679502230795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3350858392783682641950081889958294732530038325713492797273764767687853309984 : Int) * 16747626080457414250947385201907632580198314503323299722886030778679502230795 = (3350858392783682641950081889958294732530038325713492797273764767687853309984 : Int) * 16747626080457414250947385201907632580198314503323299722886030778679502230795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH3)) = q11EdgeS002G023082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 2 3 q11EdgeS002G023082F00LogH3 q11EdgeS002G023082F00LogH2 q11EdgeS002G023082F00LogH3_exact hBridge32
theorem q11EdgeS002G023082F00LogH1_exact : hsum (q11EdgeS002G023082F00LogY ^ 2) 1 5 = q11EdgeS002G023082F00LogH1 := by
  have hBridge1 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt2 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge6 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge8 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F00LogH1 = N3.frac (28325772713309977055622330272297231117580035565888048392071321014666262876021751520054923851803276121) (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F00LogH2 = N3.frac (3350858392783682641950081889958294732530038325713492797273764767687853309984) (16747626080457414250947385201907632580198314503323299722886030778679502230795) := rfl
  have hInt19 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16747626080457414250947385201907632580198314503323299722886030778679502230795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2825198089152140695009 : Int) * (3350858392783682641950081889958294732530038325713492797273764767687853309984 : Int) * (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 : Int) = (9466838728311873515174692776244457325865349631534103204216562141493398232077128849124206878669856 : Int) * 5072296050535232337106401 * 16747626080457414250947385201907632580198314503323299722886030778679502230795 := rfl
  have hBridge23 : ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH2) = N3.frac (9466838728311873515174692776244457325865349631534103204216562141493398232077128849124206878669856) (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 + (9466838728311873515174692776244457325865349631534103204216562141493398232077128849124206878669856 : Int) * 3) * (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 : Int) = (28325772713309977055622330272297231117580035565888048392071321014666262876021751520054923851803276121 : Int) * 3 * 84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH2)) = N3.frac (28325772713309977055622330272297231117580035565888048392071321014666262876021751520054923851803276121) (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28325772713309977055622330272297231117580035565888048392071321014666262876021751520054923851803276121 : Int) * 84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 = (28325772713309977055622330272297231117580035565888048392071321014666262876021751520054923851803276121 : Int) * 84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH2)) = q11EdgeS002G023082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 1 4 q11EdgeS002G023082F00LogH2 q11EdgeS002G023082F00LogH1 q11EdgeS002G023082F00LogH2_exact hBridge32
theorem q11EdgeS002G023082F00LogH0_exact : hsum (q11EdgeS002G023082F00LogY ^ 2) 0 6 = q11EdgeS002G023082F00LogH0 := by
  have hBridge1 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt2 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge6 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge8 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F00LogH0 = N3.frac (430966085279107936026079586212420723465374756118174074640323335732065827596806820901041206536887161120928280668637235082186884) (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F00LogH1 = N3.frac (28325772713309977055622330272297231117580035565888048392071321014666262876021751520054923851803276121) (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795) := rfl
  have hInt19 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2825198089152140695009 : Int) * (28325772713309977055622330272297231117580035565888048392071321014666262876021751520054923851803276121 : Int) * (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 : Int) = (80025918943401194789448001805117211772025891746553876314396565176997022554376368633034660518417793217654454515992073580089 : Int) * 5072296050535232337106401 * 84948917623744995546321466738562959980762510648769542866601313357574308433369023173617398934773818795 := rfl
  have hBridge23 : ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH1) = N3.frac (80025918943401194789448001805117211772025891746553876314396565176997022554376368633034660518417793217654454515992073580089) (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 + (80025918943401194789448001805117211772025891746553876314396565176997022554376368633034660518417793217654454515992073580089 : Int) * 1) * (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 : Int) = (430966085279107936026079586212420723465374756118174074640323335732065827596806820901041206536887161120928280668637235082186884 : Int) * 1 * 430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH1)) = N3.frac (430966085279107936026079586212420723465374756118174074640323335732065827596806820901041206536887161120928280668637235082186884) (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (430966085279107936026079586212420723465374756118174074640323335732065827596806820901041206536887161120928280668637235082186884 : Int) * 430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 = (430966085279107936026079586212420723465374756118174074640323335732065827596806820901041206536887161120928280668637235082186884 : Int) * 430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082F00LogY ^ 2) * q11EdgeS002G023082F00LogH1)) = q11EdgeS002G023082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 0 5 q11EdgeS002G023082F00LogH1 q11EdgeS002G023082F00LogH0 q11EdgeS002G023082F00LogH1_exact hBridge32
theorem q11EdgeS002G023082F00LogP0_exact : (q11EdgeS002G023082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082F00LogP0 := by
  have hBridge1 : q11EdgeS002G023082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082F00LogP1_exact : (q11EdgeS002G023082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082F00LogP1 := by
  have hBridge1 : q11EdgeS002G023082F00LogP1 = N3.frac (2825198089152140695009) (5072296050535232337106401) := rfl
  have hBridge2 : q11EdgeS002G023082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt4 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge8 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge10 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2825198089152140695009 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 1 * 5072296050535232337106401 := rfl
  have hBridge15 : (q11EdgeS002G023082F00LogP0 * (q11EdgeS002G023082F00LogY ^ 2)) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2825198089152140695009 : Int) * 5072296050535232337106401 = (2825198089152140695009 : Int) * 5072296050535232337106401 := rfl
  have hBridge19 : (q11EdgeS002G023082F00LogP0 * (q11EdgeS002G023082F00LogY ^ 2)) = q11EdgeS002G023082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 0 q11EdgeS002G023082F00LogP0 q11EdgeS002G023082F00LogP1 q11EdgeS002G023082F00LogP0_exact hBridge19
theorem q11EdgeS002G023082F00LogP2_exact : (q11EdgeS002G023082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082F00LogP2 := by
  have hBridge1 : q11EdgeS002G023082F00LogP2 = N3.frac (7981744242948907122620264066679821557510081) (25728187224275316238960606098716480080789595172801) := rfl
  have hBridge2 : q11EdgeS002G023082F00LogP1 = N3.frac (2825198089152140695009) (5072296050535232337106401) := rfl
  have hBridge3 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt4 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge8 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge10 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge9.trans hBridge8
  have hInt11 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25728187224275316238960606098716480080789595172801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2825198089152140695009 : Int) * (2825198089152140695009 : Int) * (25728187224275316238960606098716480080789595172801 : Int) = (7981744242948907122620264066679821557510081 : Int) * 5072296050535232337106401 * 5072296050535232337106401 := rfl
  have hBridge15 : (q11EdgeS002G023082F00LogP1 * (q11EdgeS002G023082F00LogY ^ 2)) = N3.frac (7981744242948907122620264066679821557510081) (25728187224275316238960606098716480080789595172801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25728187224275316238960606098716480080789595172801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25728187224275316238960606098716480080789595172801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7981744242948907122620264066679821557510081 : Int) * 25728187224275316238960606098716480080789595172801 = (7981744242948907122620264066679821557510081 : Int) * 25728187224275316238960606098716480080789595172801 := rfl
  have hBridge19 : (q11EdgeS002G023082F00LogP1 * (q11EdgeS002G023082F00LogY ^ 2)) = q11EdgeS002G023082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 1 q11EdgeS002G023082F00LogP1 q11EdgeS002G023082F00LogP2 q11EdgeS002G023082F00LogP1_exact hBridge19
theorem q11EdgeS002G023082F00LogP3_exact : (q11EdgeS002G023082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082F00LogP3 := by
  have hBridge1 : q11EdgeS002G023082F00LogP3 = N3.frac (22550008583280352243971589991171637799430261210270893586863885729) (130500982445122708448940663910968565559986866259662075762748291781918199201) := rfl
  have hBridge2 : q11EdgeS002G023082F00LogP2 = N3.frac (7981744242948907122620264066679821557510081) (25728187224275316238960606098716480080789595172801) := rfl
  have hBridge3 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt4 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge8 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge10 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge9.trans hBridge8
  have hInt11 : (25728187224275316238960606098716480080789595172801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130500982445122708448940663910968565559986866259662075762748291781918199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7981744242948907122620264066679821557510081 : Int) * (2825198089152140695009 : Int) * (130500982445122708448940663910968565559986866259662075762748291781918199201 : Int) = (22550008583280352243971589991171637799430261210270893586863885729 : Int) * 25728187224275316238960606098716480080789595172801 * 5072296050535232337106401 := rfl
  have hBridge15 : (q11EdgeS002G023082F00LogP2 * (q11EdgeS002G023082F00LogY ^ 2)) = N3.frac (22550008583280352243971589991171637799430261210270893586863885729) (130500982445122708448940663910968565559986866259662075762748291781918199201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130500982445122708448940663910968565559986866259662075762748291781918199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130500982445122708448940663910968565559986866259662075762748291781918199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22550008583280352243971589991171637799430261210270893586863885729 : Int) * 130500982445122708448940663910968565559986866259662075762748291781918199201 = (22550008583280352243971589991171637799430261210270893586863885729 : Int) * 130500982445122708448940663910968565559986866259662075762748291781918199201 := rfl
  have hBridge19 : (q11EdgeS002G023082F00LogP2 * (q11EdgeS002G023082F00LogY ^ 2)) = q11EdgeS002G023082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 2 q11EdgeS002G023082F00LogP2 q11EdgeS002G023082F00LogP3 q11EdgeS002G023082F00LogP2_exact hBridge19
theorem q11EdgeS002G023082F00LogP4_exact : (q11EdgeS002G023082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082F00LogP4 := by
  have hBridge1 : q11EdgeS002G023082F00LogP4 = N3.frac (63708241159848022489234586060841808413658180409042291018687232704154124368492416626561) (661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601) := rfl
  have hBridge2 : q11EdgeS002G023082F00LogP3 = N3.frac (22550008583280352243971589991171637799430261210270893586863885729) (130500982445122708448940663910968565559986866259662075762748291781918199201) := rfl
  have hBridge3 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt4 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge8 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge10 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge9.trans hBridge8
  have hInt11 : (130500982445122708448940663910968565559986866259662075762748291781918199201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22550008583280352243971589991171637799430261210270893586863885729 : Int) * (2825198089152140695009 : Int) * (661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601 : Int) = (63708241159848022489234586060841808413658180409042291018687232704154124368492416626561 : Int) * 130500982445122708448940663910968565559986866259662075762748291781918199201 * 5072296050535232337106401 := rfl
  have hBridge15 : (q11EdgeS002G023082F00LogP3 * (q11EdgeS002G023082F00LogY ^ 2)) = N3.frac (63708241159848022489234586060841808413658180409042291018687232704154124368492416626561) (661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63708241159848022489234586060841808413658180409042291018687232704154124368492416626561 : Int) * 661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601 = (63708241159848022489234586060841808413658180409042291018687232704154124368492416626561 : Int) * 661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601 := rfl
  have hBridge19 : (q11EdgeS002G023082F00LogP3 * (q11EdgeS002G023082F00LogY ^ 2)) = q11EdgeS002G023082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 3 q11EdgeS002G023082F00LogP3 q11EdgeS002G023082F00LogP4 q11EdgeS002G023082F00LogP3_exact hBridge19
theorem q11EdgeS002G023082F00LogP5_exact : (q11EdgeS002G023082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082F00LogP5 := by
  have hBridge1 : q11EdgeS002G023082F00LogP5 = N3.frac (179988401188046392754874834018122727005308109082501898241767035188131248717738030227228223329039977749534049) (3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001) := rfl
  have hBridge2 : q11EdgeS002G023082F00LogP4 = N3.frac (63708241159848022489234586060841808413658180409042291018687232704154124368492416626561) (661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601) := rfl
  have hBridge3 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt4 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge8 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge10 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge9.trans hBridge8
  have hInt11 : (661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63708241159848022489234586060841808413658180409042291018687232704154124368492416626561 : Int) * (2825198089152140695009 : Int) * (3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001 : Int) = (179988401188046392754874834018122727005308109082501898241767035188131248717738030227228223329039977749534049 : Int) * 661939617847363601659647792768023064785162420639762671687802441747332273506771609145070641050185601 * 5072296050535232337106401 := rfl
  have hBridge15 : (q11EdgeS002G023082F00LogP4 * (q11EdgeS002G023082F00LogY ^ 2)) = N3.frac (179988401188046392754874834018122727005308109082501898241767035188131248717738030227228223329039977749534049) (3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179988401188046392754874834018122727005308109082501898241767035188131248717738030227228223329039977749534049 : Int) * 3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001 = (179988401188046392754874834018122727005308109082501898241767035188131248717738030227228223329039977749534049 : Int) * 3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001 := rfl
  have hBridge19 : (q11EdgeS002G023082F00LogP4 * (q11EdgeS002G023082F00LogY ^ 2)) = q11EdgeS002G023082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 4 q11EdgeS002G023082F00LogP4 q11EdgeS002G023082F00LogP5 q11EdgeS002G023082F00LogP4_exact hBridge19
theorem q11EdgeS002G023082F00LogP6_exact : (q11EdgeS002G023082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082F00LogP6 := by
  have hBridge1 : q11EdgeS002G023082F00LogP6 = N3.frac (508502887106017558904723925998854559123185870424133855199508111915768391204324830648417116301230115435526525782792366940769861441) (17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401) := rfl
  have hBridge2 : q11EdgeS002G023082F00LogP5 = N3.frac (179988401188046392754874834018122727005308109082501898241767035188131248717738030227228223329039977749534049) (3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001) := rfl
  have hBridge3 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hInt4 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge8 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge10 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge9.trans hBridge8
  have hInt11 : (3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179988401188046392754874834018122727005308109082501898241767035188131248717738030227228223329039977749534049 : Int) * (2825198089152140695009 : Int) * (17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401 : Int) = (508502887106017558904723925998854559123185870424133855199508111915768391204324830648417116301230115435526525782792366940769861441 : Int) * 3357553709299983388295767310732069659118982313452681979979290435066666212266902165187596144491185012943199684785360335132001 * 5072296050535232337106401 := rfl
  have hBridge15 : (q11EdgeS002G023082F00LogP5 * (q11EdgeS002G023082F00LogY ^ 2)) = N3.frac (508502887106017558904723925998854559123185870424133855199508111915768391204324830648417116301230115435526525782792366940769861441) (17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (508502887106017558904723925998854559123185870424133855199508111915768391204324830648417116301230115435526525782792366940769861441 : Int) * 17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401 = (508502887106017558904723925998854559123185870424133855199508111915768391204324830648417116301230115435526525782792366940769861441 : Int) * 17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401 := rfl
  have hBridge19 : (q11EdgeS002G023082F00LogP5 * (q11EdgeS002G023082F00LogY ^ 2)) = q11EdgeS002G023082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00LogY ^ 2) 5 q11EdgeS002G023082F00LogP5 q11EdgeS002G023082F00LogP6 q11EdgeS002G023082F00LogP5_exact hBridge19
def q11EdgeS002G023082F00LogPositive : QI := ⟨((1169138977543 : Rat) / 549755813888), ((146142372193 : Rat) / 68719476736)⟩
theorem q11EdgeS002G023082F00LogPositive_exact : logPos q11EdgeS002G023082F00LogArgument q11EdgeS002G023082F00LogK = q11EdgeS002G023082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082F00LogArgument q11EdgeS002G023082F00LogK q11EdgeS002G023082F00LogDown q11EdgeS002G023082F00LogUp q11EdgeS002G023082F00LogY q11EdgeS002G023082F00LogH0 q11EdgeS002G023082F00LogP6 q11EdgeS002G023082F00LogPositive
    q11EdgeS002G023082F00LogDown_exact q11EdgeS002G023082F00LogUp_exact q11EdgeS002G023082F00LogY_exact q11EdgeS002G023082F00LogH0_exact q11EdgeS002G023082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F00LogDown = N3.frac (1152664220273) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082F00LogUp = N3.frac (576332110137) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G023082F00LogY = N3.frac (53152592497) (2252175848049) := rfl
  have hBridge7 : q11EdgeS002G023082F00LogH0 = N3.frac (430966085279107936026079586212420723465374756118174074640323335732065827596806820901041206536887161120928280668637235082186884) (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795) := rfl
  have hBridge8 : q11EdgeS002G023082F00LogP6 = N3.frac (508502887106017558904723925998854559123185870424133855199508111915768391204324830648417116301230115435526525782792366940769861441) (17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1152664220273 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1152664220272 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2252175848049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2252175848048 rfl
  have hInt15 : (0 : Int) * 2252175848049 ≤ (53152592497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53152592497 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G023082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53152592497 : Int) * (430966085279107936026079586212420723465374756118174074640323335732065827596806820901041206536887161120928280668637235082186884 : Int) * (970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955 : Int) = (22906964710867774631272953810439178394272990101340064165067168108486214110232129769783105614060375873931882640742917644644271748850209348 : Int) * 2252175848049 * 430886059360164534831290138210615606253602730226427520764008939166888830574252444532408171876368743327710626214121243008606795 := rfl
  have hBridge21 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogH0) = N3.frac (22906964710867774631272953810439178394272990101340064165067168108486214110232129769783105614060375873931882640742917644644271748850209348) (970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (22906964710867774631272953810439178394272990101340064165067168108486214110232129769783105614060375873931882640742917644644271748850209348 : Int) * (970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955 : Int) = (45813929421735549262545907620878356788545980202680128330134336216972428220464259539566211228120751747863765281485835289288543497700418696 : Int) * 1 * 970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogH0)) = N3.frac (45813929421735549262545907620878356788545980202680128330134336216972428220464259539566211228120751747863765281485835289288543497700418696) (970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38355695237235579566916460365276305781265486807441465772522972657042087975185081927268131690656388036433949552224729640988863557329955761787092432963821873929649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53152592497 : Int) * (508502887106017558904723925998854559123185870424133855199508111915768391204324830648417116301230115435526525782792366940769861441 : Int) * (38355695237235579566916460365276305781265486807441465772522972657042087975185081927268131690656388036433949552224729640988863557329955761787092432963821873929649 : Int) = (27028246741894146944989484486903100069845292195042231359601059307504707286316756787473851260839140225568811101566926614764834980632626208177 : Int) * 2252175848049 * 17030506419142225324307132577147349057703449230672149877445998307787214161664124387389571897972994786077322683244998917824226046116701223734717038401 := rfl
  have hBridge31 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) = N3.frac (27028246741894146944989484486903100069845292195042231359601059307504707286316756787473851260839140225568811101566926614764834980632626208177) (38355695237235579566916460365276305781265486807441465772522972657042087975185081927268131690656388036433949552224729640988863557329955761787092432963821873929649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2252175848049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53152592497 : Int) * (53152592497 : Int) * (5072296050535232337106401 : Int) = (2825198089152140695009 : Int) * 2252175848049 * 2252175848049 := rfl
  have hBridge36 : (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) = N3.frac (2825198089152140695009) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G023082F00LogY ^ 2) = (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogY) := pow_two q11EdgeS002G023082F00LogY
  have hBridge38 : (q11EdgeS002G023082F00LogY ^ 2) = N3.frac (2825198089152140695009) (5072296050535232337106401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5072296050535232337106401 - (2825198089152140695009 : Int) * 1) * (5072296050535232337106401 : Int) = (5069470852446080196411392 : Int) * 1 * 5072296050535232337106401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2)) = N3.frac (5069470852446080196411392) (5072296050535232337106401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38355695237235579566916460365276305781265486807441465772522972657042087975185081927268131690656388036433949552224729640988863557329955761787092432963821873929649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5072296050535232337106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38334331650447125974843409582690653164474701534679453663570939160000615892819714303495155412905218205907811221653205688560224311621655795257424585877667560030208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5069470852446080196411392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (27028246741894146944989484486903100069845292195042231359601059307504707286316756787473851260839140225568811101566926614764834980632626208177 : Int) * 5072296050535232337106401 * (38334331650447125974843409582690653164474701534679453663570939160000615892819714303495155412905218205907811221653205688560224311621655795257424585877667560030208 : Int) = (27028246741894146944989484486903100069845292195042231359601059307504707286316756787473851260839140225568811101566926614764834980632626208177 : Int) * 38355695237235579566916460365276305781265486807441465772522972657042087975185081927268131690656388036433949552224729640988863557329955761787092432963821873929649 * (5069470852446080196411392 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) / ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2))) = N3.frac (27028246741894146944989484486903100069845292195042231359601059307504707286316756787473851260839140225568811101566926614764834980632626208177) (38334331650447125974843409582690653164474701534679453663570939160000615892819714303495155412905218205907811221653205688560224311621655795257424585877667560030208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38334331650447125974843409582690653164474701534679453663570939160000615892819714303495155412905218205907811221653205688560224311621655795257424585877667560030208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19167165825223562987421704791345326582237350767339726831785469580000307946409857151747577706452609102953905610826602844280112155810827897628712292938833780015104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (27028246741894146944989484486903100069845292195042231359601059307504707286316756787473851260839140225568811101566926614764834980632626208177 : Int) * (19167165825223562987421704791345326582237350767339726831785469580000307946409857151747577706452609102953905610826602844280112155810827897628712292938833780015104 : Int) = (27028246741894146944989484486903100069845292195042231359601059307504707286316756787473851260839140225568811101566926614764834980632626208177 : Int) * 1 * 38334331650447125974843409582690653164474701534679453663570939160000615892819714303495155412905218205907811221653205688560224311621655795257424585877667560030208 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) / ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2)))) = N3.frac (27028246741894146944989484486903100069845292195042231359601059307504707286316756787473851260839140225568811101566926614764834980632626208177) (19167165825223562987421704791345326582237350767339726831785469580000307946409857151747577706452609102953905610826602844280112155810827897628712292938833780015104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G023082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G023082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G023082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G023082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((576332110137 : Int) * 1099511627776 - (1152664220273 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G023082F00LogUp - q11EdgeS002G023082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1152664220273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1152664220273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1152664220273 : Int) = (1 : Int) * 1099511627776 * (1152664220273 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G023082F00LogUp - q11EdgeS002G023082F00LogDown) / q11EdgeS002G023082F00LogDown) = N3.frac (1) (1152664220273) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19167165825223562987421704791345326582237350767339726831785469580000307946409857151747577706452609102953905610826602844280112155810827897628712292938833780015104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((45813929421735549262545907620878356788545980202680128330134336216972428220464259539566211228120751747863765281485835289288543497700418696 : Int) * 19167165825223562987421704791345326582237350767339726831785469580000307946409857151747577706452609102953905610826602844280112155810827897628712292938833780015104 - (27028246741894146944989484486903100069845292195042231359601059307504707286316756787473851260839140225568811101566926614764834980632626208177 : Int) * 970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955) * (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 : Int) = (348378569759265403299862152790068145511069205295967616286628507436901940893493658860231484457634656100185776938140151839718446400212192067676893232156011506129103 : Int) * 970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955 * 19167165825223562987421704791345326582237350767339726831785469580000307946409857151747577706452609102953905610826602844280112155810827897628712292938833780015104 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) / ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2))))) = N3.frac (348378569759265403299862152790068145511069205295967616286628507436901940893493658860231484457634656100185776938140151839718446400212192067676893232156011506129103) (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G023082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((348378569759265403299862152790068145511069205295967616286628507436901940893493658860231484457634656100185776938140151839718446400212192067676893232156011506129103 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040) * (703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000 : Int) = (1496631994081030495637926940087872339187737584244858852237946202340692899251855161927321717878345796286435028863675626690187273677522102045355483887115463181677692780049565682079 : Int) * 7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) / ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2))))) + ((q11EdgeS002G023082F00LogK : Rat) * L2.lo)) = N3.frac (1496631994081030495637926940087872339187737584244858852237946202340692899251855161927321717878345796286435028863675626690187273677522102045355483887115463181677692780049565682079) (703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19167165825223562987421704791345326582237350767339726831785469580000307946409857151747577706452609102953905610826602844280112155810827897628712292938833780015104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((45813929421735549262545907620878356788545980202680128330134336216972428220464259539566211228120751747863765281485835289288543497700418696 : Int) * 19167165825223562987421704791345326582237350767339726831785469580000307946409857151747577706452609102953905610826602844280112155810827897628712292938833780015104 + (27028246741894146944989484486903100069845292195042231359601059307504707286316756787473851260839140225568811101566926614764834980632626208177 : Int) * 970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955) * (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 : Int) = (348378569759265403320673902781326638658711108350883003340409382427084459040386474527010109068098558826540642408986289813406430948418725561045816167243133686425393 : Int) * 970431176151970315561834466165263622388561996709246167368314388965204703539472878928987707759878526086723089915457360732215020735108892955 * 19167165825223562987421704791345326582237350767339726831785469580000307946409857151747577706452609102953905610826602844280112155810827897628712292938833780015104 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) / ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2))))) = N3.frac (348378569759265403320673902781326638658711108350883003340409382427084459040386474527010109068098558826540642408986289813406430948418725561045816167243133686425393) (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1152664220273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((348378569759265403320673902781326638658711108350883003340409382427084459040386474527010109068098558826540642408986289813406430948418725561045816167243133686425393 : Int) * 1152664220273 + (1 : Int) * 7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040) * (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 : Int) = (348378569765667405493486489223004788645955282363366639329403438480322607168005204741892533070779856302966396557556133317014684545951916925188799193276526018733873 : Int) * 7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 * 1152664220273 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) / ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2))))) + ((q11EdgeS002G023082F00LogUp - q11EdgeS002G023082F00LogDown) / q11EdgeS002G023082F00LogDown)) = N3.frac (348378569765667405493486489223004788645955282363366639329403438480322607168005204741892533070779856302966396557556133317014684545951916925188799193276526018733873) (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G023082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((348378569765667405493486489223004788645955282363366639329403438480322607168005204741892533070779856302966396557556133317014684545951916925188799193276526018733873 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040) * (703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000 : Int) = (1496631994081641038146601791787803470396668376681592372292311271842540934183536200139769971919182949264669231426996620589647875400834904469085898802303491587283574728362740217441 : Int) * 7379358842711071750157356344667950734161380045425794830237405788300118559367795003422817416984254504637253660168242095047843179987168740587054232781451005305815040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) / ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2))))) + ((q11EdgeS002G023082F00LogUp - q11EdgeS002G023082F00LogDown) / q11EdgeS002G023082F00LogDown)) + ((q11EdgeS002G023082F00LogK : Rat) * L2.hi)) = N3.frac (1496631994081641038146601791787803470396668376681592372292311271842540934183536200139769971919182949264669231426996620589647875400834904469085898802303491587283574728362740217441) (703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2338277955086 : Int) * 703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000 ≤ (1496631994081030495637926940087872339187737584244858852237946202340692899251855161927321717878345796286435028863675626690187273677522102045355483887115463181677692780049565682079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594844689112466065298518869282382699625863161137930721235616916384255197750924140818521446128302920533039002801899040482132475270737874879005442763521402636340701064509001826304 rfl
  have hInt114 : (1496631994081030495637926940087872339187737584244858852237946202340692899251855161927321717878345796286435028863675626690187273677522102045355483887115463181677692780049565682079 : Int) * 1099511627776 < ((2338277955086 : Int)+1) * 703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108905810871423681382442391004706718228577532281124724458105406871295049381166904887542531779283606779931507696933861953918243035533558053567325713103182067659298935490998173695 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) / ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2))))) + ((q11EdgeS002G023082F00LogK : Rat) * L2.lo))) = N3.frac (2338277955086) 1099511627776 := root129_rdn_cert (2338277955086 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2338277955088 : Int)-1) * 703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000 < (1496631994081641038146601791787803470396668376681592372292311271842540934183536200139769971919182949264669231426996620589647875400834904469085898802303491587283574728362740217441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562392776668105111924236391623823622413884599036152857674200921048232227621470201722485117056530751774446207093158027226171917100573035544690771642746042442253531866374095241215 rfl
  have hInt118 : (1496631994081641038146601791787803470396668376681592372292311271842540934183536200139769971919182949264669231426996620589647875400834904469085898802303491587283574728362740217441 : Int) * 1099511627776 ≤ (2338277955088 : Int) * 703750499983889746680961260287089417854440693419055445693722323255550247132091045706063977907586527312970510498832902436050718306271432932572768476624584704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141357723315784634756724868663265795440556094382902588019521402207318019510620843983578860851055775538524303405674875209878801205698397387881996833878542261746468133625904758784 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) / ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2))))) + ((q11EdgeS002G023082F00LogUp - q11EdgeS002G023082F00LogDown) / q11EdgeS002G023082F00LogDown)) + ((q11EdgeS002G023082F00LogK : Rat) * L2.hi))) = N3.frac (2338277955088) 1099511627776 := root129_rup_cert (2338277955088 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G023082F00LogPositive.lo = N3.frac (1169138977543) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G023082F00LogPositive.hi = N3.frac (146142372193) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2338277955086 : Int) * 549755813888 = (1169138977543 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) / ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2))))) + ((q11EdgeS002G023082F00LogK : Rat) * L2.lo))) = q11EdgeS002G023082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2338277955088 : Int) * 68719476736 = (146142372193 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082F00LogY * q11EdgeS002G023082F00LogP6) / ((1 : Rat) - (q11EdgeS002G023082F00LogY ^ 2))))) + ((q11EdgeS002G023082F00LogUp - q11EdgeS002G023082F00LogDown) / q11EdgeS002G023082F00LogDown)) + ((q11EdgeS002G023082F00LogK : Rat) * L2.hi))) = q11EdgeS002G023082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G023082F00LogValue : QI := ⟨((1169138977543 : Rat) / 549755813888), ((146142372193 : Rat) / 68719476736)⟩
theorem q11EdgeS002G023082F00LogValue_exact : logI q11EdgeS002G023082F00LogArgument = q11EdgeS002G023082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082F00LogArgument q11EdgeS002G023082F00LogK q11EdgeS002G023082F00LogPositive q11EdgeS002G023082F00LogValue q11EdgeS002G023082F00LogK_exact q11EdgeS002G023082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F00LogArgument = N3.frac (212330490440688542580649110321522330388782681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (212330490440688542580649110321522330388782681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212330490440688542580649110321522330388782680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082F00LogPositive.lo = N3.frac (1169138977543) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G023082F00LogPositive.hi = N3.frac (146142372193) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G023082F00LogValue.lo = N3.frac (1169138977543) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G023082F00LogValue.hi = N3.frac (146142372193) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1169138977543 : Int) * 549755813888 = (1169138977543 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G023082F00LogPositive.lo = q11EdgeS002G023082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (146142372193 : Int) * 68719476736 = (146142372193 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G023082F00LogPositive.hi = q11EdgeS002G023082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082F00AtanMagnitude : Rat := ((4847689405038617486903 : Rat) / 303618424850000000000)
def q11EdgeS002G023082F00AtanReduced : Rat := ((303618424850000000000 : Rat) / 4847689405038617486903)
def q11EdgeS002G023082F00AtanRatio : Rat := ((303618424850000000000 : Rat) / 4847689405038617486903)
def q11EdgeS002G023082F00AtanDown : Rat := ((17216036375 : Rat) / 274877906944)
def q11EdgeS002G023082F00AtanUp : Rat := ((68864145501 : Rat) / 1099511627776)
def q11EdgeS002G023082F00AtanIndex : Nat := 0
theorem q11EdgeS002G023082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082F00AtanArgument = q11EdgeS002G023082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082F00AtanArgument = N3.frac (4847689405038617486903) (303618424850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt5 : (0 : Int) * 303618424850000000000 ≤ (4847689405038617486903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4847689405038617486903 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082F00AtanMagnitude = N3.frac (4847689405038617486903) (303618424850000000000) := rfl
  have hInt8 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4847689405038617486903 : Int) * 303618424850000000000 = (4847689405038617486903 : Int) * 303618424850000000000 := rfl
  have hBridge11 : q11EdgeS002G023082F00AtanArgument = q11EdgeS002G023082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082F00AtanMagnitude = q11EdgeS002G023082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G023082F00AtanMagnitude = N3.frac (4847689405038617486903) (303618424850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt5 : (1 : Int) * 303618424850000000000 < (4847689405038617486903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4544070980188617486902 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4847689405038617486903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4847689405038617486903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 303618424850000000000 * (4847689405038617486903 : Int) = (303618424850000000000 : Int) * 1 * (4847689405038617486903 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082F00AtanMagnitude) = N3.frac (303618424850000000000) (4847689405038617486903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082F00AtanReduced = N3.frac (303618424850000000000) (4847689405038617486903) := rfl
  have hInt14 : (4847689405038617486903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4847689405038617486903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (303618424850000000000 : Int) * 4847689405038617486903 = (303618424850000000000 : Int) * 4847689405038617486903 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082F00AtanMagnitude) = q11EdgeS002G023082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082F00AtanIndex_exact : atIdx q11EdgeS002G023082F00AtanReduced = q11EdgeS002G023082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G023082F00AtanReduced = N3.frac (303618424850000000000) (4847689405038617486903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4847689405038617486903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4847689405038617486902 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (303618424850000000000 : Int) * 8 < (1 : Int) * 4847689405038617486903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2418742006238617486902 rfl
  have hBridge13 : q11EdgeS002G023082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082F00AtanIndex]
theorem q11EdgeS002G023082F00AtanRatio_exact : (q11EdgeS002G023082F00AtanReduced - (q11EdgeS002G023082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082F00AtanReduced * ((q11EdgeS002G023082F00AtanIndex : Rat) / 4)) = q11EdgeS002G023082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G023082F00AtanReduced = N3.frac (303618424850000000000) (4847689405038617486903) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4847689405038617486903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4847689405038617486903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((303618424850000000000 : Int) * 1 - (0 : Int) * 4847689405038617486903) * (4847689405038617486903 : Int) = (303618424850000000000 : Int) * 4847689405038617486903 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082F00AtanReduced - ((q11EdgeS002G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (303618424850000000000) (4847689405038617486903) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4847689405038617486903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303618424850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4847689405038617486903 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082F00AtanReduced * ((q11EdgeS002G023082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082F00AtanReduced * ((q11EdgeS002G023082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4847689405038617486903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4847689405038617486903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (303618424850000000000 : Int) * 1 * (4847689405038617486903 : Int) = (303618424850000000000 : Int) * 4847689405038617486903 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082F00AtanReduced - ((q11EdgeS002G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082F00AtanReduced * ((q11EdgeS002G023082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (303618424850000000000) (4847689405038617486903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082F00AtanRatio = N3.frac (303618424850000000000) (4847689405038617486903) := rfl
  have hInt35 : (4847689405038617486903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4847689405038617486903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (303618424850000000000 : Int) * 4847689405038617486903 = (303618424850000000000 : Int) * 4847689405038617486903 := rfl
  have hBridge38 : ((q11EdgeS002G023082F00AtanReduced - ((q11EdgeS002G023082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082F00AtanReduced * ((q11EdgeS002G023082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082F00AtanDown_exact : rdn q11EdgeS002G023082F00AtanRatio = q11EdgeS002G023082F00AtanDown := by
  have hBridge1 : q11EdgeS002G023082F00AtanRatio = N3.frac (303618424850000000000) (4847689405038617486903) := rfl
  have hInt2 : 0 < (4847689405038617486903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68864145500 : Int) * 4847689405038617486903 ≤ (303618424850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2220840896667463613500 rfl
  have hInt4 : (303618424850000000000 : Int) * 1099511627776 < ((68864145500 : Int)+1) * 4847689405038617486903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2626848508371153873402 rfl
  have hBridge5 : (rdn q11EdgeS002G023082F00AtanRatio) = N3.frac (68864145500) 1099511627776 := root129_rdn_cert (68864145500 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68864145500 : Int) * 274877906944 = (17216036375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082F00AtanRatio) = q11EdgeS002G023082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082F00AtanUp_exact : rup q11EdgeS002G023082F00AtanRatio = q11EdgeS002G023082F00AtanUp := by
  have hBridge1 : q11EdgeS002G023082F00AtanRatio = N3.frac (303618424850000000000) (4847689405038617486903) := rfl
  have hInt2 : 0 < (4847689405038617486903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68864145501 : Int)-1) * 4847689405038617486903 < (303618424850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2220840896667463613499 rfl
  have hInt4 : (303618424850000000000 : Int) * 1099511627776 ≤ (68864145501 : Int) * 4847689405038617486903 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2626848508371153873403 rfl
  have hBridge5 : (rup q11EdgeS002G023082F00AtanRatio) = N3.frac (68864145501) 1099511627776 := root129_rup_cert (68864145501 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082F00AtanUp = N3.frac (68864145501) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68864145501 : Int) * 1099511627776 = (68864145501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082F00AtanRatio) = q11EdgeS002G023082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082F00AtanH0 : Rat := ((1704373130249003298888807337934621059477058635048824550467370684131766690431372046646123857647813045013690460465304593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS002G023082F00AtanH1 : Rat := ((7511214269849230091244685437069965866072075046488456239827818120802323858949161924865897411071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS002G023082F00AtanH2 : Rat := ((298096847085450986473074378553289396966680738069179955806152050896510133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G023082F00AtanH3 : Rat := ((563471225809799482086611124386072213075379272479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G023082F00AtanH4 : Rat := ((828468973808869649344871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G023082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082F00AtanP1 : Rat := ((296391908465323140625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G023082F00AtanP2 : Rat := ((87848163403716491189317750201113525390625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G023082F00AtanP3 : Rat := ((26037484806401088407822624677693898489775160069431304931640625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G023082F00AtanP4 : Rat := ((7717299813406073410561504415135884146297931411646278877238642282545566558837890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G023082F00AtanP5 : Rat := ((2287345219894508263263232202804333060564028424642474428932945146204439423839978315867483615875244140625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G023082F00AtanP6 : Rat := ((677950615043567524285249515087880746185601133046189254289053359985204161865051410737374351439358448260463774204254150390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G023082F00AtanH6_exact : hsum (-q11EdgeS002G023082F00AtanDown ^ 2) 6 0 = q11EdgeS002G023082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge8 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (-296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082F00AtanH5_exact : hsum (-q11EdgeS002G023082F00AtanDown ^ 2) 5 1 = q11EdgeS002G023082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge8 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (-296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-296391908465323140625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH6)) = q11EdgeS002G023082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F00AtanDown ^ 2) 5 0 q11EdgeS002G023082F00AtanH6 q11EdgeS002G023082F00AtanH5 q11EdgeS002G023082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f7ef39fa00f34fb4 : q11EdgeS002G023082F00AtanH4 = N3.frac (828468973808869649344871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanH4_exact : hsum (-q11EdgeS002G023082F00AtanDown ^ 2) 4 2 = q11EdgeS002G023082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge8 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (-296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F00AtanH4 = N3.frac (828468973808869649344871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f7ef39fa00f34fb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-296391908465323140625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-296391908465323140625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH5) = N3.frac (-296391908465323140625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-296391908465323140625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828468973808869649344871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH5)) = N3.frac (828468973808869649344871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828468973808869649344871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828468973808869649344871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH5)) = q11EdgeS002G023082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F00AtanDown ^ 2) 4 1 q11EdgeS002G023082F00AtanH5 q11EdgeS002G023082F00AtanH4 q11EdgeS002G023082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d7d9ce35ce9e554b : q11EdgeS002G023082F00AtanH3 = N3.frac (563471225809799482086611124386072213075379272479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanH3_exact : hsum (-q11EdgeS002G023082F00AtanDown ^ 2) 3 3 = q11EdgeS002G023082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge8 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (-296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F00AtanH3 = N3.frac (563471225809799482086611124386072213075379272479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d7d9ce35ce9e554b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F00AtanH4 = N3.frac (828468973808869649344871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f7ef39fa00f34fb4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-296391908465323140625 : Int) * (828468973808869649344871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-245551500251518687495731359418265847455484375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH4) = N3.frac (-245551500251518687495731359418265847455484375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-245551500251518687495731359418265847455484375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563471225809799482086611124386072213075379272479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH4)) = N3.frac (563471225809799482086611124386072213075379272479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563471225809799482086611124386072213075379272479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563471225809799482086611124386072213075379272479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH4)) = q11EdgeS002G023082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F00AtanDown ^ 2) 3 2 q11EdgeS002G023082F00AtanH4 q11EdgeS002G023082F00AtanH3 q11EdgeS002G023082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c05c6d540a652dc3 : q11EdgeS002G023082F00AtanH2 = N3.frac (298096847085450986473074378553289396966680738069179955806152050896510133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanH2_exact : hsum (-q11EdgeS002G023082F00AtanDown ^ 2) 2 4 = q11EdgeS002G023082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge8 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (-296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F00AtanH2 = N3.frac (298096847085450986473074378553289396966680738069179955806152050896510133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c05c6d540a652dc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F00AtanH3 = N3.frac (563471225809799482086611124386072213075379272479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d7d9ce35ce9e554b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-296391908465323140625 : Int) * (563471225809799482086611124386072213075379272479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-167008311983061514038696946316853588521583857589982372864955909359375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH3) = N3.frac (-167008311983061514038696946316853588521583857589982372864955909359375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-167008311983061514038696946316853588521583857589982372864955909359375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298096847085450986473074378553289396966680738069179955806152050896510133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH3)) = N3.frac (298096847085450986473074378553289396966680738069179955806152050896510133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298096847085450986473074378553289396966680738069179955806152050896510133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298096847085450986473074378553289396966680738069179955806152050896510133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH3)) = q11EdgeS002G023082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F00AtanDown ^ 2) 2 3 q11EdgeS002G023082F00AtanH3 q11EdgeS002G023082F00AtanH2 q11EdgeS002G023082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_171fefb0413bb89f : q11EdgeS002G023082F00AtanH1 = N3.frac (7511214269849230091244685437069965866072075046488456239827818120802323858949161924865897411071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanH1_exact : hsum (-q11EdgeS002G023082F00AtanDown ^ 2) 1 5 = q11EdgeS002G023082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge8 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (-296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F00AtanH1 = N3.frac (7511214269849230091244685437069965866072075046488456239827818120802323858949161924865897411071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_171fefb0413bb89f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F00AtanH2 = N3.frac (298096847085450986473074378553289396966680738069179955806152050896510133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c05c6d540a652dc3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-296391908465323140625 : Int) * (298096847085450986473074378553289396966680738069179955806152050896510133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-17670698683030483603489827291095817174152136500844142523356980011469424976130541187939290625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH2) = N3.frac (-17670698683030483603489827291095817174152136500844142523356980011469424976130541187939290625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-17670698683030483603489827291095817174152136500844142523356980011469424976130541187939290625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7511214269849230091244685437069965866072075046488456239827818120802323858949161924865897411071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH2)) = N3.frac (7511214269849230091244685437069965866072075046488456239827818120802323858949161924865897411071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7511214269849230091244685437069965866072075046488456239827818120802323858949161924865897411071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7511214269849230091244685437069965866072075046488456239827818120802323858949161924865897411071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH2)) = q11EdgeS002G023082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F00AtanDown ^ 2) 1 4 q11EdgeS002G023082F00AtanH2 q11EdgeS002G023082F00AtanH1 q11EdgeS002G023082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f89d82528afad381 : q11EdgeS002G023082F00AtanH0 = N3.frac (1704373130249003298888807337934621059477058635048824550467370684131766690431372046646123857647813045013690460465304593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanH0_exact : hsum (-q11EdgeS002G023082F00AtanDown ^ 2) 0 6 = q11EdgeS002G023082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge8 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (-296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F00AtanH0 = N3.frac (1704373130249003298888807337934621059477058635048824550467370684131766690431372046646123857647813045013690460465304593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f89d82528afad381
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F00AtanH1 = N3.frac (7511214269849230091244685437069965866072075046488456239827818120802323858949161924865897411071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_171fefb0413bb89f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-296391908465323140625 : Int) * (7511214269849230091244685437069965866072075046488456239827818120802323858949161924865897411071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-2226263132332581993028586402849213455457572103210108338139773939626133796600887960756549516889863678746614364859375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH1) = N3.frac (-2226263132332581993028586402849213455457572103210108338139773939626133796600887960756549516889863678746614364859375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-2226263132332581993028586402849213455457572103210108338139773939626133796600887960756549516889863678746614364859375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1704373130249003298888807337934621059477058635048824550467370684131766690431372046646123857647813045013690460465304593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH1)) = N3.frac (1704373130249003298888807337934621059477058635048824550467370684131766690431372046646123857647813045013690460465304593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1704373130249003298888807337934621059477058635048824550467370684131766690431372046646123857647813045013690460465304593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1704373130249003298888807337934621059477058635048824550467370684131766690431372046646123857647813045013690460465304593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082F00AtanDown ^ 2)) * q11EdgeS002G023082F00AtanH1)) = q11EdgeS002G023082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F00AtanDown ^ 2) 0 5 q11EdgeS002G023082F00AtanH1 q11EdgeS002G023082F00AtanH0 q11EdgeS002G023082F00AtanH1_exact hBridge33
theorem q11EdgeS002G023082F00AtanP0_exact : (q11EdgeS002G023082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G023082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_db3e9ad353480c8e : q11EdgeS002G023082F00AtanP1 = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanP1_exact : (q11EdgeS002G023082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G023082F00AtanP1 = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_db3e9ad353480c8e
  have hBridge2 : q11EdgeS002G023082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge10 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (296391908465323140625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F00AtanP0 * (q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296391908465323140625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (296391908465323140625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F00AtanP0 * (q11EdgeS002G023082F00AtanDown ^ 2)) = q11EdgeS002G023082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00AtanDown ^ 2) 0 q11EdgeS002G023082F00AtanP0 q11EdgeS002G023082F00AtanP1 q11EdgeS002G023082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_efaca17d1a63d7d2 : q11EdgeS002G023082F00AtanP2 = N3.frac (87848163403716491189317750201113525390625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanP2_exact : (q11EdgeS002G023082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G023082F00AtanP2 = N3.frac (87848163403716491189317750201113525390625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_efaca17d1a63d7d2
  have hBridge2 : q11EdgeS002G023082F00AtanP1 = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_db3e9ad353480c8e
  have hBridge3 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge10 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296391908465323140625 : Int) * (296391908465323140625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (87848163403716491189317750201113525390625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F00AtanP1 * (q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (87848163403716491189317750201113525390625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87848163403716491189317750201113525390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (87848163403716491189317750201113525390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F00AtanP1 * (q11EdgeS002G023082F00AtanDown ^ 2)) = q11EdgeS002G023082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00AtanDown ^ 2) 1 q11EdgeS002G023082F00AtanP1 q11EdgeS002G023082F00AtanP2 q11EdgeS002G023082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ff982c3124da5061 : q11EdgeS002G023082F00AtanP3 = N3.frac (26037484806401088407822624677693898489775160069431304931640625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanP3_exact : (q11EdgeS002G023082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G023082F00AtanP3 = N3.frac (26037484806401088407822624677693898489775160069431304931640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ff982c3124da5061
  have hBridge2 : q11EdgeS002G023082F00AtanP2 = N3.frac (87848163403716491189317750201113525390625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_efaca17d1a63d7d2
  have hBridge3 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge10 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87848163403716491189317750201113525390625 : Int) * (296391908465323140625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (26037484806401088407822624677693898489775160069431304931640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F00AtanP2 * (q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (26037484806401088407822624677693898489775160069431304931640625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26037484806401088407822624677693898489775160069431304931640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (26037484806401088407822624677693898489775160069431304931640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F00AtanP2 * (q11EdgeS002G023082F00AtanDown ^ 2)) = q11EdgeS002G023082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00AtanDown ^ 2) 2 q11EdgeS002G023082F00AtanP2 q11EdgeS002G023082F00AtanP3 q11EdgeS002G023082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3053539d4b04703e : q11EdgeS002G023082F00AtanP4 = N3.frac (7717299813406073410561504415135884146297931411646278877238642282545566558837890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanP4_exact : (q11EdgeS002G023082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G023082F00AtanP4 = N3.frac (7717299813406073410561504415135884146297931411646278877238642282545566558837890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3053539d4b04703e
  have hBridge2 : q11EdgeS002G023082F00AtanP3 = N3.frac (26037484806401088407822624677693898489775160069431304931640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ff982c3124da5061
  have hBridge3 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge10 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26037484806401088407822624677693898489775160069431304931640625 : Int) * (296391908465323140625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (7717299813406073410561504415135884146297931411646278877238642282545566558837890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F00AtanP3 * (q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (7717299813406073410561504415135884146297931411646278877238642282545566558837890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7717299813406073410561504415135884146297931411646278877238642282545566558837890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (7717299813406073410561504415135884146297931411646278877238642282545566558837890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F00AtanP3 * (q11EdgeS002G023082F00AtanDown ^ 2)) = q11EdgeS002G023082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00AtanDown ^ 2) 3 q11EdgeS002G023082F00AtanP3 q11EdgeS002G023082F00AtanP4 q11EdgeS002G023082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_97c3afee0e08c965 : q11EdgeS002G023082F00AtanP5 = N3.frac (2287345219894508263263232202804333060564028424642474428932945146204439423839978315867483615875244140625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanP5_exact : (q11EdgeS002G023082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G023082F00AtanP5 = N3.frac (2287345219894508263263232202804333060564028424642474428932945146204439423839978315867483615875244140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_97c3afee0e08c965
  have hBridge2 : q11EdgeS002G023082F00AtanP4 = N3.frac (7717299813406073410561504415135884146297931411646278877238642282545566558837890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3053539d4b04703e
  have hBridge3 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge10 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7717299813406073410561504415135884146297931411646278877238642282545566558837890625 : Int) * (296391908465323140625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2287345219894508263263232202804333060564028424642474428932945146204439423839978315867483615875244140625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F00AtanP4 * (q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (2287345219894508263263232202804333060564028424642474428932945146204439423839978315867483615875244140625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2287345219894508263263232202804333060564028424642474428932945146204439423839978315867483615875244140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2287345219894508263263232202804333060564028424642474428932945146204439423839978315867483615875244140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F00AtanP4 * (q11EdgeS002G023082F00AtanDown ^ 2)) = q11EdgeS002G023082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00AtanDown ^ 2) 4 q11EdgeS002G023082F00AtanP4 q11EdgeS002G023082F00AtanP5 q11EdgeS002G023082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_288caf726d05cb8b : q11EdgeS002G023082F00AtanP6 = N3.frac (677950615043567524285249515087880746185601133046189254289053359985204161865051410737374351439358448260463774204254150390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanP6_exact : (q11EdgeS002G023082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G023082F00AtanP6 = N3.frac (677950615043567524285249515087880746185601133046189254289053359985204161865051410737374351439358448260463774204254150390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_288caf726d05cb8b
  have hBridge2 : q11EdgeS002G023082F00AtanP5 = N3.frac (2287345219894508263263232202804333060564028424642474428932945146204439423839978315867483615875244140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_97c3afee0e08c965
  have hBridge3 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17216036375 : Int) * (17216036375 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296391908465323140625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F00AtanDown ^ 2) = (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanDown) := pow_two q11EdgeS002G023082F00AtanDown
  have hBridge10 : (q11EdgeS002G023082F00AtanDown ^ 2) = N3.frac (296391908465323140625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2287345219894508263263232202804333060564028424642474428932945146204439423839978315867483615875244140625 : Int) * (296391908465323140625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (677950615043567524285249515087880746185601133046189254289053359985204161865051410737374351439358448260463774204254150390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F00AtanP5 * (q11EdgeS002G023082F00AtanDown ^ 2)) = N3.frac (677950615043567524285249515087880746185601133046189254289053359985204161865051410737374351439358448260463774204254150390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (677950615043567524285249515087880746185601133046189254289053359985204161865051410737374351439358448260463774204254150390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (677950615043567524285249515087880746185601133046189254289053359985204161865051410737374351439358448260463774204254150390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F00AtanP5 * (q11EdgeS002G023082F00AtanDown ^ 2)) = q11EdgeS002G023082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F00AtanDown ^ 2) 5 q11EdgeS002G023082F00AtanP5 q11EdgeS002G023082F00AtanP6 q11EdgeS002G023082F00AtanP5_exact hBridge19
def q11EdgeS002G023082F00AtanSeries : QI := ⟨((28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125 : Rat) / (9009 * 2 ^ 494)), ((28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G023082F00AtanShifted : QI := ⟨((28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125 : Rat) / (9009 * 2 ^ 494)), ((28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G023082F00AtanPositive : QI := ⟨((66277610839899524672896584163294946102971292479596686696352013062799572189860382470463380498586847637672781446123109778452675727079724974272740931722067451904669164813 : Rat) / (859165191650390625 * 2 ^ 494)), ((66277610839939492585901657957375201587537468753879408444671620628150872583892875200877167794337358298325187733903756272238038599024018346379718443665306710924293135091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G023082F00AtanValue : QI := ⟨((829167257063 : Rat) / 549755813888), ((103645907133 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_06fb76e1ca7418a6 : q11EdgeS002G023082F00AtanSeries.lo = N3.frac (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b51446b5bc29aaa2 : q11EdgeS002G023082F00AtanSeries.hi = N3.frac (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanSeries_exact : atser q11EdgeS002G023082F00AtanRatio = q11EdgeS002G023082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082F00AtanRatio q11EdgeS002G023082F00AtanDown q11EdgeS002G023082F00AtanUp q11EdgeS002G023082F00AtanH0 q11EdgeS002G023082F00AtanP6 q11EdgeS002G023082F00AtanSeries
    q11EdgeS002G023082F00AtanDown_exact q11EdgeS002G023082F00AtanUp_exact q11EdgeS002G023082F00AtanH0_exact q11EdgeS002G023082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F00AtanDown = N3.frac (17216036375) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G023082F00AtanUp = N3.frac (68864145501) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082F00AtanH0 = N3.frac (1704373130249003298888807337934621059477058635048824550467370684131766690431372046646123857647813045013690460465304593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f89d82528afad381
  have hBridge7 : q11EdgeS002G023082F00AtanP6 = N3.frac (677950615043567524285249515087880746185601133046189254289053359985204161865051410737374351439358448260463774204254150390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_288caf726d05cb8b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (17216036375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17216036375 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (17216036375 : Int) * (1704373130249003298888807337934621059477058635048824550467370684131766690431372046646123857647813045013690460465304593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (29342549806939453601164704210249353531798079939008413361839276948621130635479865596217865086020071322155207340361183298542570375 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanH0) = N3.frac (29342549806939453601164704210249353531798079939008413361839276948621130635479865596217865086020071322155207340361183298542570375) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17216036375 : Int) * (677950615043567524285249515087880746185601133046189254289053359985204161865051410737374351439358448260463774204254150390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (11671622449043680707863551527704066247993451607764408756974467409821244312470112928499702406372028651915699811070226132869720458984375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanP6) = N3.frac (11671622449043680707863551527704066247993451607764408756974467409821244312470112928499702406372028651915699811070226132869720458984375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11671622449043680707863551527704066247993451607764408756974467409821244312470112928499702406372028651915699811070226132869720458984375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (11671622449043680707863551527704066247993451607764408756974467409821244312470112928499702406372028651915699811070226132869720458984375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanP6) / (13 : Rat)) = N3.frac (11671622449043680707863551527704066247993451607764408756974467409821244312470112928499702406372028651915699811070226132869720458984375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((29342549806939453601164704210249353531798079939008413361839276948621130635479865596217865086020071322155207340361183298542570375 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (11671622449043680707863551527704066247993451607764408756974467409821244312470112928499702406372028651915699811070226132869720458984375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanH0) - ((q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanP6) / (13 : Rat))) = N3.frac (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((29342549806939453601164704210249353531798079939008413361839276948621130635479865596217865086020071322155207340361183298542570375 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (11671622449043680707863551527704066247993451607764408756974467409821244312470112928499702406372028651915699811070226132869720458984375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (28821784935886611463283719426156720806495681502117466319673462117213183489638746272349568647719734317498567094356287398154079423324925388773236798219875 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanH0) + ((q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanP6) / (13 : Rat))) = N3.frac (28821784935886611463283719426156720806495681502117466319673462117213183489638746272349568647719734317498567094356287398154079423324925388773236798219875) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68864145501 : Int) * 274877906944 - (17216036375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G023082F00AtanUp - q11EdgeS002G023082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((28821784935886611463283719426156720806495681502117466319673462117213183489638746272349568647719734317498567094356287398154079423324925388773236798219875 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanH0) + ((q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G023082F00AtanUp - q11EdgeS002G023082F00AtanDown)) = N3.frac (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082F00AtanSeries.lo = N3.frac (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06fb76e1ca7418a6
  have hBridge52 : q11EdgeS002G023082F00AtanSeries.hi = N3.frac (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b51446b5bc29aaa2
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanH0) - ((q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanP6) / (13 : Rat))) = q11EdgeS002G023082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanH0) + ((q11EdgeS002G023082F00AtanDown * q11EdgeS002G023082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G023082F00AtanUp - q11EdgeS002G023082F00AtanDown)) = q11EdgeS002G023082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b91f271251a2b893 : q11EdgeS002G023082F00AtanShifted.lo = N3.frac (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_540cf0560d3bc37b : q11EdgeS002G023082F00AtanShifted.hi = N3.frac (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanShifted_exact : atanS q11EdgeS002G023082F00AtanReduced = q11EdgeS002G023082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082F00AtanReduced q11EdgeS002G023082F00AtanRatio q11EdgeS002G023082F00AtanIndex q11EdgeS002G023082F00AtanSeries q11EdgeS002G023082F00AtanShifted
    q11EdgeS002G023082F00AtanIndex_exact q11EdgeS002G023082F00AtanRatio_exact q11EdgeS002G023082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F00AtanSeries.lo = N3.frac (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06fb76e1ca7418a6
  have hBridge5 : q11EdgeS002G023082F00AtanSeries.hi = N3.frac (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b51446b5bc29aaa2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082F00AtanSeries.lo) = N3.frac (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082F00AtanSeries.hi) = N3.frac (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082F00AtanShifted.lo = N3.frac (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b91f271251a2b893
  have hBridge17 : q11EdgeS002G023082F00AtanShifted.hi = N3.frac (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_540cf0560d3bc37b
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082F00AtanSeries.lo) = q11EdgeS002G023082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082F00AtanSeries.hi) = q11EdgeS002G023082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_949c85ed8ac687bd : q11EdgeS002G023082F00AtanPositive.lo = N3.frac (66277610839899524672896584163294946102971292479596686696352013062799572189860382470463380498586847637672781446123109778452675727079724974272740931722067451904669164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57392880c21fb86d : q11EdgeS002G023082F00AtanPositive.hi = N3.frac (66277610839939492585901657957375201587537468753879408444671620628150872583892875200877167794337358298325187733903756272238038599024018346379718443665306710924293135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G023082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F00AtanPositive_exact : atanP q11EdgeS002G023082F00AtanMagnitude = q11EdgeS002G023082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082F00AtanMagnitude q11EdgeS002G023082F00AtanReduced q11EdgeS002G023082F00AtanShifted q11EdgeS002G023082F00AtanPositive
    q11EdgeS002G023082F00AtanReduced_exact q11EdgeS002G023082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F00AtanMagnitude = N3.frac (4847689405038617486903) (303618424850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt7 : (1 : Int) * 303618424850000000000 < (4847689405038617486903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4544070980188617486902 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082F00AtanShifted.lo = N3.frac (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b91f271251a2b893
  have hBridge24 : q11EdgeS002G023082F00AtanShifted.hi = N3.frac (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_540cf0560d3bc37b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (28821784936305689227583183264682087730352515604516951440853113215138043982721522550532839168759456248754906035933049609811733951133131035241856922117731 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66277610839899524672896584163294946102971292479596686696352013062799572189860382470463380498586847637672781446123109778452675727079724974272740931722067451904669164813 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082F00AtanShifted.hi) = N3.frac (66277610839899524672896584163294946102971292479596686696352013062799572189860382470463380498586847637672781446123109778452675727079724974272740931722067451904669164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (28821784935886595286415005051615259707613264104281646600749533755742646323026916260104951564143215416911031862724575842994141279991505231340680645876125 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66277610839939492585901657957375201587537468753879408444671620628150872583892875200877167794337358298325187733903756272238038599024018346379718443665306710924293135091 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082F00AtanShifted.lo) = N3.frac (66277610839939492585901657957375201587537468753879408444671620628150872583892875200877167794337358298325187733903756272238038599024018346379718443665306710924293135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082F00AtanPositive.lo = N3.frac (66277610839899524672896584163294946102971292479596686696352013062799572189860382470463380498586847637672781446123109778452675727079724974272740931722067451904669164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_949c85ed8ac687bd
  have hBridge46 : q11EdgeS002G023082F00AtanPositive.hi = N3.frac (66277610839939492585901657957375201587537468753879408444671620628150872583892875200877167794337358298325187733903756272238038599024018346379718443665306710924293135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57392880c21fb86d
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66277610839899524672896584163294946102971292479596686696352013062799572189860382470463380498586847637672781446123109778452675727079724974272740931722067451904669164813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66277610839899524672896584163294946102971292479596686696352013062799572189860382470463380498586847637672781446123109778452675727079724974272740931722067451904669164813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082F00AtanShifted.hi) = q11EdgeS002G023082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66277610839939492585901657957375201587537468753879408444671620628150872583892875200877167794337358298325187733903756272238038599024018346379718443665306710924293135091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66277610839939492585901657957375201587537468753879408444671620628150872583892875200877167794337358298325187733903756272238038599024018346379718443665306710924293135091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082F00AtanShifted.lo) = q11EdgeS002G023082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082F00AtanValue_exact : atanI q11EdgeS002G023082F00AtanArgument = q11EdgeS002G023082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082F00AtanArgument q11EdgeS002G023082F00AtanMagnitude q11EdgeS002G023082F00AtanPositive q11EdgeS002G023082F00AtanValue
    q11EdgeS002G023082F00AtanMagnitude_exact q11EdgeS002G023082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F00AtanArgument = N3.frac (4847689405038617486903) (303618424850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt7 : (0 : Int) * 303618424850000000000 ≤ (4847689405038617486903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4847689405038617486903 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082F00AtanPositive.lo = N3.frac (66277610839899524672896584163294946102971292479596686696352013062799572189860382470463380498586847637672781446123109778452675727079724974272740931722067451904669164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_949c85ed8ac687bd
  have hBridge10 : q11EdgeS002G023082F00AtanPositive.hi = N3.frac (66277610839939492585901657957375201587537468753879408444671620628150872583892875200877167794337358298325187733903756272238038599024018346379718443665306710924293135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_57392880c21fb86d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1658334514126 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66277610839899524672896584163294946102971292479596686696352013062799572189860382470463380498586847637672781446123109778452675727079724974272740931722067451904669164813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2424979933186842282415343424479758577336902768563253739274518432356300589363886107898627797096299229732160816887898261906110694103181070185791958171384978296052645888 rfl
  have hInt13 : (66277610839899524672896584163294946102971292479596686696352013062799572189860382470463380498586847637672781446123109778452675727079724974272740931722067451904669164813 : Int) * 1099511627776 < ((1658334514126 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41518508644620617112142171330530608998427348274044129226491333207120221277866220879076118581808386970547340468225777153195593701044800433446033347428615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G023082F00AtanPositive.lo) = N3.frac (1658334514126) 1099511627776 := root129_rdn_cert (1658334514126 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1658334514128 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66277610839939492585901657957375201587537468753879408444671620628150872583892875200877167794337358298325187733903756272238038599024018346379718443665306710924293135091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2426676442397629964039769286777511530319088052524177650441260313896057374283790704596985495360004638448784343345622141108653858386118530691445255466226466087675887615 rfl
  have hInt17 : (66277610839939492585901657957375201587537468753879408444671620628150872583892875200877167794337358298325187733903756272238038599024018346379718443665306710924293135091 : Int) * 1099511627776 ≤ (1658334514128 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41516812135409829430517745468232856045445162990083205315324591325580464492946316282377760883544681561830716941768053273993050536761862972940380050133773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G023082F00AtanPositive.hi) = N3.frac (1658334514128) 1099511627776 := root129_rup_cert (1658334514128 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082F00AtanValue.lo = N3.frac (829167257063) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G023082F00AtanValue.hi = N3.frac (103645907133) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658334514126 : Int) * 549755813888 = (829167257063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082F00AtanPositive.lo) = q11EdgeS002G023082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658334514128 : Int) * 68719476736 = (103645907133 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082F00AtanPositive.hi) = q11EdgeS002G023082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082F00 : EV := ⟨⟨((501446299395 : Rat) / 1099511627776), ((501446299399 : Rat) / 1099511627776)⟩, ⟨((1169138977543 : Rat) / 1099511627776), ((146142372193 : Rat) / 137438953472)⟩, ⟨((829167257063 : Rat) / 549755813888), ((103645907133 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G023082F00AtU_exact : edge q11EdgeS002G023082F00U q11EdgeS002G023082Y = q11EdgeS002G023082F00 := by
  refine q11Edge082_exact q11EdgeS002G023082F00U q11EdgeS002G023082Y q11EdgeS002G023082F00LogArgument q11EdgeS002G023082F00AtanArgument q11EdgeS002G023082F00LogValue q11EdgeS002G023082F00AtanValue q11EdgeS002G023082F00
    q11EdgeS002G023082F00LogArgument_exact q11EdgeS002G023082F00AtanArgument_exact q11EdgeS002G023082F00LogValue_exact q11EdgeS002G023082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F00U = N3.frac (14543068215115852460709) (5031641552646805205000) := rfl
  have hBridge5 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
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
  have hInt17 : 0 < (5031641552646805205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031641552646805204999 rfl
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (14543068215115852460709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14543068215115852460709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082F00LogValue.lo = N3.frac (1169138977543) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G023082F00LogValue.hi = N3.frac (146142372193) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1169138977543 : Int) * (1099511627776 : Int) = (1169138977543 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.lo) = N3.frac (1169138977543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (146142372193 : Int) * (137438953472 : Int) = (146142372193 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.hi) = N3.frac (146142372193) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082F00AtanValue.lo = N3.frac (829167257063) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G023082F00AtanValue.hi = N3.frac (103645907133) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1169138977543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (69627349767 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.lo) - (1 : Rat)) = N3.frac (69627349767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14543068215115852460709 : Int) * (69627349767 : Int) * (5532348393936048792155539374080000 : Int) = (1012595297299211855708153167804803 : Int) * 5031641552646805205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.lo) - (1 : Rat))) = N3.frac (1012595297299211855708153167804803) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (829167257063 : Int) * (4322147182762538118871515136 : Int) = (1180080264968733268197890625 : Int) * 1006328310529361041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082F00AtanValue.lo) = N3.frac (1180080264968733268197890625) (4322147182762538118871515136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1012595297299211855708153167804803 : Int) * 4322147182762538118871515136 + (1180080264968733268197890625 : Int) * 5532348393936048792155539374080000) * (5532348393936048792155539374080000 : Int) = (2523098036459190439001453167804803 : Int) * 5532348393936048792155539374080000 * 4322147182762538118871515136 := rfl
  have hBridge57 : ((q11EdgeS002G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F00AtanValue.lo)) = N3.frac (2523098036459190439001453167804803) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((146142372193 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (8703418721 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.hi) - (1 : Rat)) = N3.frac (8703418721) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14543068215115852460709 : Int) * (8703418721 : Int) * (691543549242006099019442421760000 : Int) = (126574412164219365490408627533189 : Int) * 5031641552646805205000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.hi) - (1 : Rat))) = N3.frac (126574412164219365490408627533189) (691543549242006099019442421760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540268397845317264858939392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (103645907133 : Int) * (540268397845317264858939392 : Int) = (147510033121269559945546875 : Int) * 1006328310529361041 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082F00AtanValue.hi) = N3.frac (147510033121269559945546875) (540268397845317264858939392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540268397845317264858939392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((126574412164219365490408627533189 : Int) * 540268397845317264858939392 + (147510033121269559945546875 : Int) * 691543549242006099019442421760000) * (691543549242006099019442421760000 : Int) = (315387254559444402220708627533189 : Int) * 691543549242006099019442421760000 * 540268397845317264858939392 := rfl
  have hBridge77 : ((q11EdgeS002G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F00AtanValue.hi)) = N3.frac (315387254559444402220708627533189) (691543549242006099019442421760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5532348393936048792155539374080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (501446299395 : Int) * 5532348393936048792155539374080000 ≤ (2523098036459190439001453167804803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570549867109084179860040479408128 rfl
  have hInt80 : (2523098036459190439001453167804803 : Int) * 1099511627776 < ((501446299395 : Int)+1) * 5532348393936048792155539374080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2961798526826964612295498894671871 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F00AtanValue.lo))) = N3.frac (501446299395) 1099511627776 := root129_rdn_cert (501446299395 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (691543549242006099019442421760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((501446299399 : Int)-1) * 691543549242006099019442421760000 < (315387254559444402220708627533189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495846152817253430336378753777663 rfl
  have hInt84 : (315387254559444402220708627533189 : Int) * 1099511627776 ≤ (501446299399 : Int) * 691543549242006099019442421760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195697396424752668683063667982336 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F00AtanValue.hi))) = N3.frac (501446299399) 1099511627776 := root129_rup_cert (501446299399 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082F00.g.lo = N3.frac (501446299395) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (501446299395 : Int) * 1099511627776 = (501446299395 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F00AtanValue.lo))) = q11EdgeS002G023082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082F00.g.hi = N3.frac (501446299399) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (501446299399 : Int) * 1099511627776 = (501446299399 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F00AtanValue.hi))) = q11EdgeS002G023082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082F00.l.lo = N3.frac (1169138977543) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1169138977543 : Int) * 1099511627776 = (1169138977543 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.lo) = q11EdgeS002G023082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082F00.l.hi = N3.frac (146142372193) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (146142372193 : Int) * 137438953472 = (146142372193 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F00LogValue.hi) = q11EdgeS002G023082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082F00.a.lo = N3.frac (829167257063) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (829167257063 : Int) * 549755813888 = (829167257063 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G023082F00AtanValue.lo = q11EdgeS002G023082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082F00.a.hi = N3.frac (103645907133) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (103645907133 : Int) * 68719476736 = (103645907133 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G023082F00AtanValue.hi = q11EdgeS002G023082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082F00_exact : edge (q11EdgeS002G023082X + frequencyEdge 0) q11EdgeS002G023082Y = q11EdgeS002G023082F00 := by
  rw [q11EdgeS002G023082F00U_exact]
  exact q11EdgeS002G023082F00AtU_exact

end Li2Lean.P0.Q11Data
end
