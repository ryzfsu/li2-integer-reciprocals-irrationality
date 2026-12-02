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
def q11EdgeS002G023082E0U : Rat := ((12027247438792449858209 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082E0LogArgument : Rat := ((145484338285115100776105793814859464204687681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082E0AtanArgument : Rat := ((12027247438792449858209 : Rat) / 910855274550000000000)
theorem q11EdgeS002G023082E0U_exact : q11EdgeS002G023082X = q11EdgeS002G023082E0U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082E0U = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12027247438792449858209 : Int) * 5031641552646805205000 = (12027247438792449858209 : Int) * 5031641552646805205000 := rfl
  have hBridge6 : q11EdgeS002G023082X = q11EdgeS002G023082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G023082E0LogArgument_exact : q11EdgeS002G023082E0U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082E0LogArgument := by
  have hBridge1 : q11EdgeS002G023082E0U = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12027247438792449858209 : Int) * (12027247438792449858209 : Int) * (25317416714321952595474113293215092025000000 : Int) = (144654680953939544898403293814859464204687681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082E0U * q11EdgeS002G023082E0U) = N3.frac (144654680953939544898403293814859464204687681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0U ^ 2) = (q11EdgeS002G023082E0U * q11EdgeS002G023082E0U) := pow_two q11EdgeS002G023082E0U
  have hBridge8 : (q11EdgeS002G023082E0U ^ 2) = N3.frac (144654680953939544898403293814859464204687681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144654680953939544898403293814859464204687681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (145484338285115100776105793814859464204687681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082E0U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (145484338285115100776105793814859464204687681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082E0LogArgument = N3.frac (145484338285115100776105793814859464204687681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145484338285115100776105793814859464204687681 : Int) * 25317416714321952595474113293215092025000000 = (145484338285115100776105793814859464204687681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082E0U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082E0AtanArgument_exact : q11EdgeS002G023082E0U / q11EdgeS002G023082Y = q11EdgeS002G023082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G023082E0U = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12027247438792449858209 : Int) * 1006328310529361041 * (910855274550000000000 : Int) = (12027247438792449858209 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082E0U / q11EdgeS002G023082Y) = N3.frac (12027247438792449858209) (910855274550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082E0AtanArgument = N3.frac (12027247438792449858209) (910855274550000000000) := rfl
  have hInt10 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12027247438792449858209 : Int) * 910855274550000000000 = (12027247438792449858209 : Int) * 910855274550000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082E0U / q11EdgeS002G023082Y) = q11EdgeS002G023082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082E0LogK : Int := 3
def q11EdgeS002G023082E0LogDown : Rat := ((1542541055 : Rat) / 2147483648)
def q11EdgeS002G023082E0LogUp : Rat := ((789781020161 : Rat) / 1099511627776)
def q11EdgeS002G023082E0LogY : Rat := ((-604942593 : Rat) / 3690024703)
theorem q11EdgeS002G023082E0LogK_exact : logRed q11EdgeS002G023082E0LogArgument = q11EdgeS002G023082E0LogK := by
  have hBridge1 : q11EdgeS002G023082E0LogArgument = N3.frac (145484338285115100776105793814859464204687681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3568093679293585566555243170102444694777279 : Int) * 145484338285115100776105793814859464204687681 + (20503740714496964858349990841135588748756242 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082E0LogArgument.num = (145484338285115100776105793814859464204687681 : Int) ∧ q11EdgeS002G023082E0LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (-3568093679293585566555243170102444694777279) (20503740714496964858349990841135588748756242) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145484338285115100776105793814859464204687681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145484338285115100776105793814859464204687681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145484338285115100776105793814859464204687681 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25317416714321952595474113293215092025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25317416714321952595474113293215092025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25317416714321952595474113293215092025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101269666857287810381896453172860368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145484338285115100776105793814859464204687681 : Int) * 1 * (101269666857287810381896453172860368100000000 : Int) = (145484338285115100776105793814859464204687681 : Int) * 25317416714321952595474113293215092025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082E0LogArgument / pow2z (2 : Int)) = N3.frac (145484338285115100776105793814859464204687681) (101269666857287810381896453172860368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (101269666857287810381896453172860368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101269666857287810381896453172860368099999999 rfl
  have hInt41 : (4 : Int) * 101269666857287810381896453172860368100000000 < (145484338285115100776105793814859464204687681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31374347426194060800731568753136920214063042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G023082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G023082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145484338285115100776105793814859464204687681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G023082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G023082E0LogDown_exact : rdn (q11EdgeS002G023082E0LogArgument / pow2z q11EdgeS002G023082E0LogK) = q11EdgeS002G023082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G023082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E0LogArgument = N3.frac (145484338285115100776105793814859464204687681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202539333714575620763792906345720736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145484338285115100776105793814859464204687681 : Int) * 1 * (202539333714575620763792906345720736200000000 : Int) = (145484338285115100776105793814859464204687681 : Int) * 25317416714321952595474113293215092025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E0LogArgument / pow2z q11EdgeS002G023082E0LogK) = N3.frac (145484338285115100776105793814859464204687681) (202539333714575620763792906345720736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202539333714575620763792906345720736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (789781020160 : Int) * 202539333714575620763792906345720736200000000 ≤ (145484338285115100776105793814859464204687681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156924817560722319066101577873115594004627456 rfl
  have hInt18 : (145484338285115100776105793814859464204687681 : Int) * 1099511627776 < ((789781020160 : Int)+1) * 202539333714575620763792906345720736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45614516153853301697691328472605142195372543 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082E0LogArgument / pow2z q11EdgeS002G023082E0LogK)) = N3.frac (789781020160) 1099511627776 := root129_rdn_cert (789781020160 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082E0LogDown = N3.frac (1542541055) (2147483648) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789781020160 : Int) * 2147483648 = (1542541055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082E0LogArgument / pow2z q11EdgeS002G023082E0LogK)) = q11EdgeS002G023082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082E0LogUp_exact : rup (q11EdgeS002G023082E0LogArgument / pow2z q11EdgeS002G023082E0LogK) = q11EdgeS002G023082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G023082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E0LogArgument = N3.frac (145484338285115100776105793814859464204687681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202539333714575620763792906345720736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145484338285115100776105793814859464204687681 : Int) * 1 * (202539333714575620763792906345720736200000000 : Int) = (145484338285115100776105793814859464204687681 : Int) * 25317416714321952595474113293215092025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E0LogArgument / pow2z q11EdgeS002G023082E0LogK) = N3.frac (145484338285115100776105793814859464204687681) (202539333714575620763792906345720736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202539333714575620763792906345720736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((789781020161 : Int)-1) * 202539333714575620763792906345720736200000000 < (145484338285115100776105793814859464204687681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156924817560722319066101577873115594004627455 rfl
  have hInt18 : (145484338285115100776105793814859464204687681 : Int) * 1099511627776 ≤ (789781020161 : Int) * 202539333714575620763792906345720736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45614516153853301697691328472605142195372544 rfl
  have hBridge19 : (rup (q11EdgeS002G023082E0LogArgument / pow2z q11EdgeS002G023082E0LogK)) = N3.frac (789781020161) 1099511627776 := root129_rup_cert (789781020161 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082E0LogUp = N3.frac (789781020161) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789781020161 : Int) * 1099511627776 = (789781020161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082E0LogArgument / pow2z q11EdgeS002G023082E0LogK)) = q11EdgeS002G023082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082E0LogY_exact : logCoordinate q11EdgeS002G023082E0LogDown = q11EdgeS002G023082E0LogY := by
  have hBridge1 : q11EdgeS002G023082E0LogDown = N3.frac (1542541055) (2147483648) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1542541055 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (-604942593 : Int) * 2147483648 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082E0LogDown - (1 : Rat)) = N3.frac (-604942593) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1542541055 : Int) * 1 + (1 : Int) * 2147483648) * (2147483648 : Int) = (3690024703 : Int) * 2147483648 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082E0LogDown + (1 : Rat)) = N3.frac (3690024703) (2147483648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-604942593 : Int) * 2147483648 * (3690024703 : Int) = (-604942593 : Int) * 2147483648 * (3690024703 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082E0LogDown - (1 : Rat)) / (q11EdgeS002G023082E0LogDown + (1 : Rat))) = N3.frac (-604942593) (3690024703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082E0LogDown = ((q11EdgeS002G023082E0LogDown - (1 : Rat)) / (q11EdgeS002G023082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082E0LogDown = N3.frac (-604942593) (3690024703) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt23 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-604942593 : Int) * 3690024703 = (-604942593 : Int) * 3690024703 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082E0LogDown = q11EdgeS002G023082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082E0LogH0 : Rat := ((181840361021344246013498486077625643303264555682987768630234099156911190256586219219988501005895948 : Rat) / 180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865)
def q11EdgeS002G023082E0LogH1 : Rat := ((13451710449892571983485596773891972064584713364690861006701613807302604887242401 : Rat) / 39702346267006261206957986567539457347960849064002234704478943509334322289613955)
def q11EdgeS002G023082E0LogH2 : Rat := ((198198053481465951114990056469925147261526741775958463685728 : Rat) / 971933096145544389002195975188757005695375368077915614881665)
def q11EdgeS002G023082E0LogH3 : Rat := ((2083003986636634304869070249977527657271 : Rat) / 14276042081192023237378155198796751631437)
def q11EdgeS002G023082E0LogH4 : Rat := ((153072705263682693140 : Rat) / 1348011948566273582691)
def q11EdgeS002G023082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082E0LogP1 : Rat := ((365955540825563649 : Rat) / 13616282308750238209)
def q11EdgeS002G023082E0LogP2 : Rat := ((133923457860930782629886258550195201 : Rat) / 185403143911584717368547470114243527681)
def q11EdgeS002G023082E0LogP3 : Rat := ((49010031450726508018310397330671017951020139799848449 : Rat) / 2524501548429985425979729805685083131676299657345235363329)
def q11EdgeS002G023082E0LogP4 : Rat := ((17935492565428503036221651003384361371563894009517720957610475203430401 : Rat) / 34374325772299793252777477547653209825074328193941328748466617756999413237761)
def q11EdgeS002G023082E0LogP5 : Rat := ((6563592881754263848939660067825791168444310200198755887758349006656660479939559167093249 : Rat) / 468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049)
def q11EdgeS002G023082E0LogP6 : Rat := ((2401983182801201464152667311977034579389116152574102200396791436197518816683938458328553933586363367705601 : Rat) / 6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241)
theorem q11EdgeS002G023082E0LogH6_exact : hsum (q11EdgeS002G023082E0LogY ^ 2) 6 0 = q11EdgeS002G023082E0LogH6 := by
  have hBridge1 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt2 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge6 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge8 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082E0LogH5_exact : hsum (q11EdgeS002G023082E0LogY ^ 2) 5 1 = q11EdgeS002G023082E0LogH5 := by
  have hBridge1 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt2 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge6 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge8 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (365955540825563649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13616282308750238209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH6)) = q11EdgeS002G023082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 5 0 q11EdgeS002G023082E0LogH6 q11EdgeS002G023082E0LogH5 q11EdgeS002G023082E0LogH6_exact hBridge32
theorem q11EdgeS002G023082E0LogH4_exact : hsum (q11EdgeS002G023082E0LogY ^ 2) 4 2 = q11EdgeS002G023082E0LogH4 := by
  have hBridge1 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt2 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge6 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge8 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E0LogH4 = N3.frac (153072705263682693140) (1348011948566273582691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149779105396252620299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (365955540825563649 : Int) * (1 : Int) * (149779105396252620299 : Int) = (365955540825563649 : Int) * 13616282308750238209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH5) = N3.frac (365955540825563649) (149779105396252620299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149779105396252620299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1348011948566273582691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149779105396252620299 + (365955540825563649 : Int) * 9) * (1348011948566273582691 : Int) = (153072705263682693140 : Int) * 9 * 149779105396252620299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH5)) = N3.frac (153072705263682693140) (1348011948566273582691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1348011948566273582691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1348011948566273582691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153072705263682693140 : Int) * 1348011948566273582691 = (153072705263682693140 : Int) * 1348011948566273582691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH5)) = q11EdgeS002G023082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 4 1 q11EdgeS002G023082E0LogH5 q11EdgeS002G023082E0LogH4 q11EdgeS002G023082E0LogH5_exact hBridge32
theorem q11EdgeS002G023082E0LogH3_exact : hsum (q11EdgeS002G023082E0LogY ^ 2) 3 3 = q11EdgeS002G023082E0LogH3 := by
  have hBridge1 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt2 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge6 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge8 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E0LogH3 = N3.frac (2083003986636634304869070249977527657271) (14276042081192023237378155198796751631437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E0LogH4 = N3.frac (153072705263682693140) (1348011948566273582691) := rfl
  have hInt19 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1348011948566273582691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2039434583027431891054022171256678804491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (365955540825563649 : Int) * (153072705263682693140 : Int) * (2039434583027431891054022171256678804491 : Int) = (6224200515600344830721154102978407540 : Int) * 13616282308750238209 * 1348011948566273582691 := rfl
  have hBridge23 : ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH4) = N3.frac (6224200515600344830721154102978407540) (2039434583027431891054022171256678804491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2039434583027431891054022171256678804491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14276042081192023237378155198796751631437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2039434583027431891054022171256678804491 + (6224200515600344830721154102978407540 : Int) * 7) * (14276042081192023237378155198796751631437 : Int) = (2083003986636634304869070249977527657271 : Int) * 7 * 2039434583027431891054022171256678804491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH4)) = N3.frac (2083003986636634304869070249977527657271) (14276042081192023237378155198796751631437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14276042081192023237378155198796751631437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14276042081192023237378155198796751631437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2083003986636634304869070249977527657271 : Int) * 14276042081192023237378155198796751631437 = (2083003986636634304869070249977527657271 : Int) * 14276042081192023237378155198796751631437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH4)) = q11EdgeS002G023082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 3 2 q11EdgeS002G023082E0LogH4 q11EdgeS002G023082E0LogH3 q11EdgeS002G023082E0LogH4_exact hBridge32
theorem q11EdgeS002G023082E0LogH2_exact : hsum (q11EdgeS002G023082E0LogY ^ 2) 2 4 = q11EdgeS002G023082E0LogH2 := by
  have hBridge1 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt2 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge6 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge8 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E0LogH2 = N3.frac (198198053481465951114990056469925147261526741775958463685728) (971933096145544389002195975188757005695375368077915614881665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E0LogH3 = N3.frac (2083003986636634304869070249977527657271) (14276042081192023237378155198796751631437) := rfl
  have hInt19 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14276042081192023237378155198796751631437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194386619229108877800439195037751401139075073615583122976333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (365955540825563649 : Int) * (2083003986636634304869070249977527657271 : Int) * (194386619229108877800439195037751401139075073615583122976333 : Int) = (762286850471414662910172286434749224490333632075068141879 : Int) * 13616282308750238209 * 14276042081192023237378155198796751631437 := rfl
  have hBridge23 : ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH3) = N3.frac (762286850471414662910172286434749224490333632075068141879) (194386619229108877800439195037751401139075073615583122976333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194386619229108877800439195037751401139075073615583122976333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (971933096145544389002195975188757005695375368077915614881665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 194386619229108877800439195037751401139075073615583122976333 + (762286850471414662910172286434749224490333632075068141879 : Int) * 5) * (971933096145544389002195975188757005695375368077915614881665 : Int) = (198198053481465951114990056469925147261526741775958463685728 : Int) * 5 * 194386619229108877800439195037751401139075073615583122976333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH3)) = N3.frac (198198053481465951114990056469925147261526741775958463685728) (971933096145544389002195975188757005695375368077915614881665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (971933096145544389002195975188757005695375368077915614881665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (971933096145544389002195975188757005695375368077915614881665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198198053481465951114990056469925147261526741775958463685728 : Int) * 971933096145544389002195975188757005695375368077915614881665 = (198198053481465951114990056469925147261526741775958463685728 : Int) * 971933096145544389002195975188757005695375368077915614881665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH3)) = q11EdgeS002G023082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 2 3 q11EdgeS002G023082E0LogH3 q11EdgeS002G023082E0LogH2 q11EdgeS002G023082E0LogH3_exact hBridge32
theorem q11EdgeS002G023082E0LogH1_exact : hsum (q11EdgeS002G023082E0LogY ^ 2) 1 5 = q11EdgeS002G023082E0LogH1 := by
  have hBridge1 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt2 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge6 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge8 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E0LogH1 = N3.frac (13451710449892571983485596773891972064584713364690861006701613807302604887242401) (39702346267006261206957986567539457347960849064002234704478943509334322289613955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E0LogH2 = N3.frac (198198053481465951114990056469925147261526741775958463685728) (971933096145544389002195975188757005695375368077915614881665) := rfl
  have hInt19 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (971933096145544389002195975188757005695375368077915614881665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13234115422335420402319328855846485782653616354667411568159647836444774096537985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (365955540825563649 : Int) * (198198053481465951114990056469925147261526741775958463685728 : Int) * (13234115422335420402319328855846485782653616354667411568159647836444774096537985 : Int) = (72531675852383860388755972681828760643699003341149812847321990285943596901472 : Int) * 13616282308750238209 * 971933096145544389002195975188757005695375368077915614881665 := rfl
  have hBridge23 : ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH2) = N3.frac (72531675852383860388755972681828760643699003341149812847321990285943596901472) (13234115422335420402319328855846485782653616354667411568159647836444774096537985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13234115422335420402319328855846485782653616354667411568159647836444774096537985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39702346267006261206957986567539457347960849064002234704478943509334322289613955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13234115422335420402319328855846485782653616354667411568159647836444774096537985 + (72531675852383860388755972681828760643699003341149812847321990285943596901472 : Int) * 3) * (39702346267006261206957986567539457347960849064002234704478943509334322289613955 : Int) = (13451710449892571983485596773891972064584713364690861006701613807302604887242401 : Int) * 3 * 13234115422335420402319328855846485782653616354667411568159647836444774096537985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH2)) = N3.frac (13451710449892571983485596773891972064584713364690861006701613807302604887242401) (39702346267006261206957986567539457347960849064002234704478943509334322289613955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39702346267006261206957986567539457347960849064002234704478943509334322289613955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39702346267006261206957986567539457347960849064002234704478943509334322289613955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13451710449892571983485596773891972064584713364690861006701613807302604887242401 : Int) * 39702346267006261206957986567539457347960849064002234704478943509334322289613955 = (13451710449892571983485596773891972064584713364690861006701613807302604887242401 : Int) * 39702346267006261206957986567539457347960849064002234704478943509334322289613955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH2)) = q11EdgeS002G023082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 1 4 q11EdgeS002G023082E0LogH2 q11EdgeS002G023082E0LogH1 q11EdgeS002G023082E0LogH2_exact hBridge32
theorem q11EdgeS002G023082E0LogH0_exact : hsum (q11EdgeS002G023082E0LogY ^ 2) 0 6 = q11EdgeS002G023082E0LogH0 := by
  have hBridge1 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt2 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge6 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge8 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E0LogH0 = N3.frac (181840361021344246013498486077625643303264555682987768630234099156911190256586219219988501005895948) (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E0LogH1 = N3.frac (13451710449892571983485596773891972064584713364690861006701613807302604887242401) (39702346267006261206957986567539457347960849064002234704478943509334322289613955) := rfl
  have hInt19 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39702346267006261206957986567539457347960849064002234704478943509334322289613955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (365955540825563649 : Int) * (13451710449892571983485596773891972064584713364690861006701613807302604887242401 : Int) * (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 : Int) = (1640909324239774095503362011431143850052299348188426869248562556455759487954317768922870039027083 : Int) * 13616282308750238209 * 39702346267006261206957986567539457347960849064002234704478943509334322289613955 := rfl
  have hBridge23 : ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH1) = N3.frac (1640909324239774095503362011431143850052299348188426869248562556455759487954317768922870039027083) (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 + (1640909324239774095503362011431143850052299348188426869248562556455759487954317768922870039027083 : Int) * 1) * (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 : Int) = (181840361021344246013498486077625643303264555682987768630234099156911190256586219219988501005895948 : Int) * 1 * 180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH1)) = N3.frac (181840361021344246013498486077625643303264555682987768630234099156911190256586219219988501005895948) (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181840361021344246013498486077625643303264555682987768630234099156911190256586219219988501005895948 : Int) * 180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 = (181840361021344246013498486077625643303264555682987768630234099156911190256586219219988501005895948 : Int) * 180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082E0LogY ^ 2) * q11EdgeS002G023082E0LogH1)) = q11EdgeS002G023082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 0 5 q11EdgeS002G023082E0LogH1 q11EdgeS002G023082E0LogH0 q11EdgeS002G023082E0LogH1_exact hBridge32
theorem q11EdgeS002G023082E0LogP0_exact : (q11EdgeS002G023082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082E0LogP0 := by
  have hBridge1 : q11EdgeS002G023082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082E0LogP1_exact : (q11EdgeS002G023082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082E0LogP1 := by
  have hBridge1 : q11EdgeS002G023082E0LogP1 = N3.frac (365955540825563649) (13616282308750238209) := rfl
  have hBridge2 : q11EdgeS002G023082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt4 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge8 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge10 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (365955540825563649 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 1 * 13616282308750238209 := rfl
  have hBridge15 : (q11EdgeS002G023082E0LogP0 * (q11EdgeS002G023082E0LogY ^ 2)) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (365955540825563649 : Int) * 13616282308750238209 = (365955540825563649 : Int) * 13616282308750238209 := rfl
  have hBridge19 : (q11EdgeS002G023082E0LogP0 * (q11EdgeS002G023082E0LogY ^ 2)) = q11EdgeS002G023082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 0 q11EdgeS002G023082E0LogP0 q11EdgeS002G023082E0LogP1 q11EdgeS002G023082E0LogP0_exact hBridge19
theorem q11EdgeS002G023082E0LogP2_exact : (q11EdgeS002G023082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082E0LogP2 := by
  have hBridge1 : q11EdgeS002G023082E0LogP2 = N3.frac (133923457860930782629886258550195201) (185403143911584717368547470114243527681) := rfl
  have hBridge2 : q11EdgeS002G023082E0LogP1 = N3.frac (365955540825563649) (13616282308750238209) := rfl
  have hBridge3 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt4 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge8 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge10 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge9.trans hBridge8
  have hInt11 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185403143911584717368547470114243527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (365955540825563649 : Int) * (365955540825563649 : Int) * (185403143911584717368547470114243527681 : Int) = (133923457860930782629886258550195201 : Int) * 13616282308750238209 * 13616282308750238209 := rfl
  have hBridge15 : (q11EdgeS002G023082E0LogP1 * (q11EdgeS002G023082E0LogY ^ 2)) = N3.frac (133923457860930782629886258550195201) (185403143911584717368547470114243527681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185403143911584717368547470114243527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185403143911584717368547470114243527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133923457860930782629886258550195201 : Int) * 185403143911584717368547470114243527681 = (133923457860930782629886258550195201 : Int) * 185403143911584717368547470114243527681 := rfl
  have hBridge19 : (q11EdgeS002G023082E0LogP1 * (q11EdgeS002G023082E0LogY ^ 2)) = q11EdgeS002G023082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 1 q11EdgeS002G023082E0LogP1 q11EdgeS002G023082E0LogP2 q11EdgeS002G023082E0LogP1_exact hBridge19
theorem q11EdgeS002G023082E0LogP3_exact : (q11EdgeS002G023082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082E0LogP3 := by
  have hBridge1 : q11EdgeS002G023082E0LogP3 = N3.frac (49010031450726508018310397330671017951020139799848449) (2524501548429985425979729805685083131676299657345235363329) := rfl
  have hBridge2 : q11EdgeS002G023082E0LogP2 = N3.frac (133923457860930782629886258550195201) (185403143911584717368547470114243527681) := rfl
  have hBridge3 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt4 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge8 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge10 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge9.trans hBridge8
  have hInt11 : (185403143911584717368547470114243527681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2524501548429985425979729805685083131676299657345235363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133923457860930782629886258550195201 : Int) * (365955540825563649 : Int) * (2524501548429985425979729805685083131676299657345235363329 : Int) = (49010031450726508018310397330671017951020139799848449 : Int) * 185403143911584717368547470114243527681 * 13616282308750238209 := rfl
  have hBridge15 : (q11EdgeS002G023082E0LogP2 * (q11EdgeS002G023082E0LogY ^ 2)) = N3.frac (49010031450726508018310397330671017951020139799848449) (2524501548429985425979729805685083131676299657345235363329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2524501548429985425979729805685083131676299657345235363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2524501548429985425979729805685083131676299657345235363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49010031450726508018310397330671017951020139799848449 : Int) * 2524501548429985425979729805685083131676299657345235363329 = (49010031450726508018310397330671017951020139799848449 : Int) * 2524501548429985425979729805685083131676299657345235363329 := rfl
  have hBridge19 : (q11EdgeS002G023082E0LogP2 * (q11EdgeS002G023082E0LogY ^ 2)) = q11EdgeS002G023082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 2 q11EdgeS002G023082E0LogP2 q11EdgeS002G023082E0LogP3 q11EdgeS002G023082E0LogP2_exact hBridge19
theorem q11EdgeS002G023082E0LogP4_exact : (q11EdgeS002G023082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082E0LogP4 := by
  have hBridge1 : q11EdgeS002G023082E0LogP4 = N3.frac (17935492565428503036221651003384361371563894009517720957610475203430401) (34374325772299793252777477547653209825074328193941328748466617756999413237761) := rfl
  have hBridge2 : q11EdgeS002G023082E0LogP3 = N3.frac (49010031450726508018310397330671017951020139799848449) (2524501548429985425979729805685083131676299657345235363329) := rfl
  have hBridge3 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt4 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge8 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge10 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge9.trans hBridge8
  have hInt11 : (2524501548429985425979729805685083131676299657345235363329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34374325772299793252777477547653209825074328193941328748466617756999413237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49010031450726508018310397330671017951020139799848449 : Int) * (365955540825563649 : Int) * (34374325772299793252777477547653209825074328193941328748466617756999413237761 : Int) = (17935492565428503036221651003384361371563894009517720957610475203430401 : Int) * 2524501548429985425979729805685083131676299657345235363329 * 13616282308750238209 := rfl
  have hBridge15 : (q11EdgeS002G023082E0LogP3 * (q11EdgeS002G023082E0LogY ^ 2)) = N3.frac (17935492565428503036221651003384361371563894009517720957610475203430401) (34374325772299793252777477547653209825074328193941328748466617756999413237761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34374325772299793252777477547653209825074328193941328748466617756999413237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34374325772299793252777477547653209825074328193941328748466617756999413237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17935492565428503036221651003384361371563894009517720957610475203430401 : Int) * 34374325772299793252777477547653209825074328193941328748466617756999413237761 = (17935492565428503036221651003384361371563894009517720957610475203430401 : Int) * 34374325772299793252777477547653209825074328193941328748466617756999413237761 := rfl
  have hBridge19 : (q11EdgeS002G023082E0LogP3 * (q11EdgeS002G023082E0LogY ^ 2)) = q11EdgeS002G023082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 3 q11EdgeS002G023082E0LogP3 q11EdgeS002G023082E0LogP4 q11EdgeS002G023082E0LogP3_exact hBridge19
theorem q11EdgeS002G023082E0LogP5_exact : (q11EdgeS002G023082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082E0LogP5 := by
  have hBridge1 : q11EdgeS002G023082E0LogP5 = N3.frac (6563592881754263848939660067825791168444310200198755887758349006656660479939559167093249) (468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049) := rfl
  have hBridge2 : q11EdgeS002G023082E0LogP4 = N3.frac (17935492565428503036221651003384361371563894009517720957610475203430401) (34374325772299793252777477547653209825074328193941328748466617756999413237761) := rfl
  have hBridge3 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt4 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge8 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge10 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge9.trans hBridge8
  have hInt11 : (34374325772299793252777477547653209825074328193941328748466617756999413237761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17935492565428503036221651003384361371563894009517720957610475203430401 : Int) * (365955540825563649 : Int) * (468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049 : Int) = (6563592881754263848939660067825791168444310200198755887758349006656660479939559167093249 : Int) * 34374325772299793252777477547653209825074328193941328748466617756999413237761 * 13616282308750238209 := rfl
  have hBridge15 : (q11EdgeS002G023082E0LogP4 * (q11EdgeS002G023082E0LogY ^ 2)) = N3.frac (6563592881754263848939660067825791168444310200198755887758349006656660479939559167093249) (468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6563592881754263848939660067825791168444310200198755887758349006656660479939559167093249 : Int) * 468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049 = (6563592881754263848939660067825791168444310200198755887758349006656660479939559167093249 : Int) * 468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049 := rfl
  have hBridge19 : (q11EdgeS002G023082E0LogP4 * (q11EdgeS002G023082E0LogY ^ 2)) = q11EdgeS002G023082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 4 q11EdgeS002G023082E0LogP4 q11EdgeS002G023082E0LogP5 q11EdgeS002G023082E0LogP4_exact hBridge19
theorem q11EdgeS002G023082E0LogP6_exact : (q11EdgeS002G023082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082E0LogP6 := by
  have hBridge1 : q11EdgeS002G023082E0LogP6 = N3.frac (2401983182801201464152667311977034579389116152574102200396791436197518816683938458328553933586363367705601) (6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241) := rfl
  have hBridge2 : q11EdgeS002G023082E0LogP5 = N3.frac (6563592881754263848939660067825791168444310200198755887758349006656660479939559167093249) (468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049) := rfl
  have hBridge3 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hInt4 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge8 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge10 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge9.trans hBridge8
  have hInt11 : (468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6563592881754263848939660067825791168444310200198755887758349006656660479939559167093249 : Int) * (365955540825563649 : Int) * (6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241 : Int) = (2401983182801201464152667311977034579389116152574102200396791436197518816683938458328553933586363367705601 : Int) * 468050523888583043942844478094011686891460406064413874703858536624559560438004938833936703810049 * 13616282308750238209 := rfl
  have hBridge15 : (q11EdgeS002G023082E0LogP5 * (q11EdgeS002G023082E0LogY ^ 2)) = N3.frac (2401983182801201464152667311977034579389116152574102200396791436197518816683938458328553933586363367705601) (6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2401983182801201464152667311977034579389116152574102200396791436197518816683938458328553933586363367705601 : Int) * 6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241 = (2401983182801201464152667311977034579389116152574102200396791436197518816683938458328553933586363367705601 : Int) * 6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241 := rfl
  have hBridge19 : (q11EdgeS002G023082E0LogP5 * (q11EdgeS002G023082E0LogY ^ 2)) = q11EdgeS002G023082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0LogY ^ 2) 5 q11EdgeS002G023082E0LogP5 q11EdgeS002G023082E0LogP6 q11EdgeS002G023082E0LogP5_exact hBridge19
def q11EdgeS002G023082E0LogPositive : QI := ⟨((240322438117 : Rat) / 137438953472), ((961289752609 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082E0LogPositive_exact : logPos q11EdgeS002G023082E0LogArgument q11EdgeS002G023082E0LogK = q11EdgeS002G023082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082E0LogArgument q11EdgeS002G023082E0LogK q11EdgeS002G023082E0LogDown q11EdgeS002G023082E0LogUp q11EdgeS002G023082E0LogY q11EdgeS002G023082E0LogH0 q11EdgeS002G023082E0LogP6 q11EdgeS002G023082E0LogPositive
    q11EdgeS002G023082E0LogDown_exact q11EdgeS002G023082E0LogUp_exact q11EdgeS002G023082E0LogY_exact q11EdgeS002G023082E0LogH0_exact q11EdgeS002G023082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E0LogDown = N3.frac (1542541055) (2147483648) := rfl
  have hBridge5 : q11EdgeS002G023082E0LogUp = N3.frac (789781020161) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082E0LogY = N3.frac (-604942593) (3690024703) := rfl
  have hBridge7 : q11EdgeS002G023082E0LogH0 = N3.frac (181840361021344246013498486077625643303264555682987768630234099156911190256586219219988501005895948) (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865) := rfl
  have hBridge8 : q11EdgeS002G023082E0LogP6 = N3.frac (2401983182801201464152667311977034579389116152574102200396791436197518816683938458328553933586363367705601) (6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (2147483648 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147483647 rfl
  have hInt11 : (0 : Int) * 2147483648 < (1542541055 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1542541054 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (3690024703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3690024702 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-604942593 : Int) * 1 < (0 : Int) * 3690024703 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604942592 rfl
  have hBridge16 : q11EdgeS002G023082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G023082E0LogY) = N3.frac (604942593) (3690024703) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-604942593) (3690024703))
  have hInt18 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-604942593 : Int) * (181840361021344246013498486077625643303264555682987768630234099156911190256586219219988501005895948 : Int) * (664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095 : Int) = (-110002979508308116529035687169373255943169945679859506742457874141000969304535602783006281228689803071313164 : Int) * 3690024703 * 180199451697104471917995124066194499453212256334799341760985536600455430768631901451065630966868865 := rfl
  have hBridge22 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogH0) = N3.frac (-110002979508308116529035687169373255943169945679859506742457874141000969304535602783006281228689803071313164) (664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-110002979508308116529035687169373255943169945679859506742457874141000969304535602783006281228689803071313164 : Int) * (664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095 : Int) = (-220005959016616233058071374338746511886339891359719013484915748282001938609071205566012562457379606142626328 : Int) * 1 * 664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogH0)) = N3.frac (-220005959016616233058071374338746511886339891359719013484915748282001938609071205566012562457379606142626328) (664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23516926205902308480205594089011834368404510889696653250597084740518808583861468023216169355572602578505792584271346871239423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (604942593 : Int) * (2401983182801201464152667311977034579389116152574102200396791436197518816683938458328553933586363367705601 : Int) * (23516926205902308480205594089011834368404510889696653250597084740518808583861468023216169355572602578505792584271346871239423 : Int) = (1453061934946151817239911111573727254906316281316361009755040640293521093131073392433697862524084445100038729563393 : Int) * 3690024703 * 6373108068025394051191422088702432832576218904975892582960056335568333614990833849497990570924533612398906637962241 := rfl
  have hBridge32 : ((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) = N3.frac (1453061934946151817239911111573727254906316281316361009755040640293521093131073392433697862524084445100038729563393) (23516926205902308480205594089011834368404510889696653250597084740518808583861468023216169355572602578505792584271346871239423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (3690024703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-604942593 : Int) * (-604942593 : Int) * (13616282308750238209 : Int) = (365955540825563649 : Int) * 3690024703 * 3690024703 := rfl
  have hBridge37 : (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) = N3.frac (365955540825563649) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G023082E0LogY ^ 2) = (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogY) := pow_two q11EdgeS002G023082E0LogY
  have hBridge39 : (q11EdgeS002G023082E0LogY ^ 2) = N3.frac (365955540825563649) (13616282308750238209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13616282308750238209 - (365955540825563649 : Int) * 1) * (13616282308750238209 : Int) = (13250326767924674560 : Int) * 1 * 13616282308750238209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2)) = N3.frac (13250326767924674560) (13616282308750238209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23516926205902308480205594089011834368404510889696653250597084740518808583861468023216169355572602578505792584271346871239423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13616282308750238209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (22884877805825785695521426338765878921854335882652075531141686191515146245882945096107052448763137809653364702088616287928320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13250326767924674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1453061934946151817239911111573727254906316281316361009755040640293521093131073392433697862524084445100038729563393 : Int) * 13616282308750238209 * (22884877805825785695521426338765878921854335882652075531141686191515146245882945096107052448763137809653364702088616287928320 : Int) = (1453061934946151817239911111573727254906316281316361009755040640293521093131073392433697862524084445100038729563393 : Int) * 23516926205902308480205594089011834368404510889696653250597084740518808583861468023216169355572602578505792584271346871239423 * (13250326767924674560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) / ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2))) = N3.frac (1453061934946151817239911111573727254906316281316361009755040640293521093131073392433697862524084445100038729563393) (22884877805825785695521426338765878921854335882652075531141686191515146245882945096107052448763137809653364702088616287928320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22884877805825785695521426338765878921854335882652075531141686191515146245882945096107052448763137809653364702088616287928320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11442438902912892847760713169382939460927167941326037765570843095757573122941472548053526224381568904826682351044308143964160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1453061934946151817239911111573727254906316281316361009755040640293521093131073392433697862524084445100038729563393 : Int) * (11442438902912892847760713169382939460927167941326037765570843095757573122941472548053526224381568904826682351044308143964160 : Int) = (1453061934946151817239911111573727254906316281316361009755040640293521093131073392433697862524084445100038729563393 : Int) * 1 * 22884877805825785695521426338765878921854335882652075531141686191515146245882945096107052448763137809653364702088616287928320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) / ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2)))) = N3.frac (1453061934946151817239911111573727254906316281316361009755040640293521093131073392433697862524084445100038729563393) (11442438902912892847760713169382939460927167941326037765570843095757573122941472548053526224381568904826682351044308143964160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G023082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G023082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G023082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G023082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((789781020161 : Int) * 2147483648 - (1542541055 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := rfl
  have hBridge71 : (q11EdgeS002G023082E0LogUp - q11EdgeS002G023082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789781020160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1542541055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 2147483648 * (789781020160 : Int) = (1 : Int) * 1099511627776 * (1542541055 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G023082E0LogUp - q11EdgeS002G023082E0LogDown) / q11EdgeS002G023082E0LogDown) = N3.frac (1) (789781020160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11442438902912892847760713169382939460927167941326037765570843095757573122941472548053526224381568904826682351044308143964160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-220005959016616233058071374338746511886339891359719013484915748282001938609071205566012562457379606142626328 : Int) * 11442438902912892847760713169382939460927167941326037765570843095757573122941472548053526224381568904826682351044308143964160 - (1453061934946151817239911111573727254906316281316361009755040640293521093131073392433697862524084445100038729563393 : Int) * 664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095) * (80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120 : Int) = (-26501371354360606126506163127852099910022716656831422869500973165727494370030991675761018936151326029453220748793251771378439 : Int) * 664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095 * 11442438902912892847760713169382939460927167941326037765570843095757573122941472548053526224381568904826682351044308143964160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) / ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2))))) = N3.frac (-26501371354360606126506163127852099910022716656831422869500973165727494370030991675761018936151326029453220748793251771378439) (80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G023082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26501371354360606126506163127852099910022716656831422869500973165727494370030991675761018936151326029453220748793251771378439 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120) * (7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000 : Int) = (13356762713965702860777066369650287485296102045156744322835019200668432890380035843835811944407248144779552124673677189305479421440848884137 : Int) * 80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) / ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2))))) + ((q11EdgeS002G023082E0LogK : Rat) * L2.lo)) = N3.frac (13356762713965702860777066369650287485296102045156744322835019200668432890380035843835811944407248144779552124673677189305479421440848884137) (7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11442438902912892847760713169382939460927167941326037765570843095757573122941472548053526224381568904826682351044308143964160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-220005959016616233058071374338746511886339891359719013484915748282001938609071205566012562457379606142626328 : Int) * 11442438902912892847760713169382939460927167941326037765570843095757573122941472548053526224381568904826682351044308143964160 + (1453061934946151817239911111573727254906316281316361009755040640293521093131073392433697862524084445100038729563393 : Int) * 664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095) * (80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120 : Int) = (-26501371334017739037260037686493344347990535088142994931071919029156925405921696371925991442079555954116038517392709557490937 : Int) * 664940428229370774949171798037807510185073218577777809646176151681391180586757993868293723942027886411572095 * 11442438902912892847760713169382939460927167941326037765570843095757573122941472548053526224381568904826682351044308143964160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) / ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2))))) = N3.frac (-26501371334017739037260037686493344347990535088142994931071919029156925405921696371925991442079555954116038517392709557490937) (80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789781020160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16019414464078049986864998437136115245298035117856452871799180334060602372118061567274936714134196466757355291462031401549824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26501371334017739037260037686493344347990535088142994931071919029156925405921696371925991442079555954116038517392709557490937 : Int) * 789781020160 + (1 : Int) * 80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120) * (16019414464078049986864998437136115245298035117856452871799180334060602372118061567274936714134196466757355291462031401549824 : Int) = (-5300274266783264445285577262688833152731218521692604125552757276536038206873780250717563660047083846535899024699722984339301 : Int) * 80097072320390249934324992185680576226490175589282264358995901670303011860590307836374683570670982333786776457310157007749120 * 789781020160 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) / ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2))))) + ((q11EdgeS002G023082E0LogUp - q11EdgeS002G023082E0LogDown) / q11EdgeS002G023082E0LogDown)) = N3.frac (-5300274266783264445285577262688833152731218521692604125552757276536038206873780250717563660047083846535899024699722984339301) (16019414464078049986864998437136115245298035117856452871799180334060602372118061567274936714134196466757355291462031401549824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G023082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16019414464078049986864998437136115245298035117856452871799180334060602372118061567274936714134196466757355291462031401549824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5300274266783264445285577262688833152731218521692604125552757276536038206873780250717563660047083846535899024699722984339301 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 16019414464078049986864998437136115245298035117856452871799180334060602372118061567274936714134196466757355291462031401549824) * (7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000 : Int) = (13356762715915421708082227658042269077109151268572638256170958351461045932137531545357123673027555849732063881189814293023597548250153166423 : Int) * 16019414464078049986864998437136115245298035117856452871799180334060602372118061567274936714134196466757355291462031401549824 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) / ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2))))) + ((q11EdgeS002G023082E0LogUp - q11EdgeS002G023082E0LogDown) / q11EdgeS002G023082E0LogDown)) + ((q11EdgeS002G023082E0LogK : Rat) * L2.hi)) = N3.frac (13356762715915421708082227658042269077109151268572638256170958351461045932137531545357123673027555849732063881189814293023597548250153166423) (7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1922579504936 : Int) * 7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000 ≤ (13356762713965702860777066369650287485296102045156744322835019200668432890380035843835811944407248144779552124673677189305479421440848884137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5801638677838056005819373300424302951023848751884286772457693598984437901925692920792236409579634111773155194176306352498471896706094989312 rfl
  have hInt115 : (13356762713965702860777066369650287485296102045156744322835019200668432890380035843835811944407248144779552124673677189305479421440848884137 : Int) * 1099511627776 < ((1922579504936 : Int)+1) * 7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1837013391290958003115123787596076709247812585899742650206557887822718838319201854252651473670696082107572235910798159501528103293905010687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) / ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2))))) + ((q11EdgeS002G023082E0LogK : Rat) * L2.lo))) = N3.frac (1922579504936) 1099511627776 := root129_rdn_cert (1922579504936 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1922579505218 : Int)-1) * 7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000 < (13356762715915421708082227658042269077109151268572638256170958351461045932137531545357123673027555849732063881189814293023597548250153166423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3078950758629398701314745127290965130709246506933704533476111945444152522130759423213632538567787818123629060398141952048608455073357365247 rfl
  have hInt119 : (13356762715915421708082227658042269077109151268572638256170958351461045932137531545357123673027555849732063881189814293023597548250153166423 : Int) * 1099511627776 ≤ (1922579505218 : Int) * 7638652069129014008934497088020379660271661337784029422664251486807156740244894775044887883250330193880727430087104512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4559701310499615307619751960729414529562414830850324889188139541363004218114135351831255344682542375757098369688962559951391544926642634752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) / ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2))))) + ((q11EdgeS002G023082E0LogUp - q11EdgeS002G023082E0LogDown) / q11EdgeS002G023082E0LogDown)) + ((q11EdgeS002G023082E0LogK : Rat) * L2.hi))) = N3.frac (1922579505218) 1099511627776 := root129_rup_cert (1922579505218 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G023082E0LogPositive.lo = N3.frac (240322438117) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G023082E0LogPositive.hi = N3.frac (961289752609) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1922579504936 : Int) * 137438953472 = (240322438117 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) / ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2))))) + ((q11EdgeS002G023082E0LogK : Rat) * L2.lo))) = q11EdgeS002G023082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1922579505218 : Int) * 549755813888 = (961289752609 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G023082E0LogY * q11EdgeS002G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082E0LogY) * q11EdgeS002G023082E0LogP6) / ((1 : Rat) - (q11EdgeS002G023082E0LogY ^ 2))))) + ((q11EdgeS002G023082E0LogUp - q11EdgeS002G023082E0LogDown) / q11EdgeS002G023082E0LogDown)) + ((q11EdgeS002G023082E0LogK : Rat) * L2.hi))) = q11EdgeS002G023082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G023082E0LogValue : QI := ⟨((240322438117 : Rat) / 137438953472), ((961289752609 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082E0LogValue_exact : logI q11EdgeS002G023082E0LogArgument = q11EdgeS002G023082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082E0LogArgument q11EdgeS002G023082E0LogK q11EdgeS002G023082E0LogPositive q11EdgeS002G023082E0LogValue q11EdgeS002G023082E0LogK_exact q11EdgeS002G023082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E0LogArgument = N3.frac (145484338285115100776105793814859464204687681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (145484338285115100776105793814859464204687681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145484338285115100776105793814859464204687680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082E0LogPositive.lo = N3.frac (240322438117) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G023082E0LogPositive.hi = N3.frac (961289752609) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G023082E0LogValue.lo = N3.frac (240322438117) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G023082E0LogValue.hi = N3.frac (961289752609) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (240322438117 : Int) * 137438953472 = (240322438117 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G023082E0LogPositive.lo = q11EdgeS002G023082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (961289752609 : Int) * 549755813888 = (961289752609 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G023082E0LogPositive.hi = q11EdgeS002G023082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082E0AtanMagnitude : Rat := ((12027247438792449858209 : Rat) / 910855274550000000000)
def q11EdgeS002G023082E0AtanReduced : Rat := ((910855274550000000000 : Rat) / 12027247438792449858209)
def q11EdgeS002G023082E0AtanRatio : Rat := ((910855274550000000000 : Rat) / 12027247438792449858209)
def q11EdgeS002G023082E0AtanDown : Rat := ((41634462527 : Rat) / 549755813888)
def q11EdgeS002G023082E0AtanUp : Rat := ((83268925055 : Rat) / 1099511627776)
def q11EdgeS002G023082E0AtanIndex : Nat := 0
theorem q11EdgeS002G023082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082E0AtanArgument = q11EdgeS002G023082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082E0AtanArgument = N3.frac (12027247438792449858209) (910855274550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (0 : Int) * 910855274550000000000 ≤ (12027247438792449858209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027247438792449858209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082E0AtanMagnitude = N3.frac (12027247438792449858209) (910855274550000000000) := rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12027247438792449858209 : Int) * 910855274550000000000 = (12027247438792449858209 : Int) * 910855274550000000000 := rfl
  have hBridge11 : q11EdgeS002G023082E0AtanArgument = q11EdgeS002G023082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082E0AtanMagnitude = q11EdgeS002G023082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G023082E0AtanMagnitude = N3.frac (12027247438792449858209) (910855274550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (1 : Int) * 910855274550000000000 < (12027247438792449858209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11116392164242449858208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12027247438792449858209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12027247438792449858209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 910855274550000000000 * (12027247438792449858209 : Int) = (910855274550000000000 : Int) * 1 * (12027247438792449858209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082E0AtanMagnitude) = N3.frac (910855274550000000000) (12027247438792449858209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082E0AtanReduced = N3.frac (910855274550000000000) (12027247438792449858209) := rfl
  have hInt14 : (12027247438792449858209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12027247438792449858209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (910855274550000000000 : Int) * 12027247438792449858209 = (910855274550000000000 : Int) * 12027247438792449858209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082E0AtanMagnitude) = q11EdgeS002G023082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082E0AtanIndex_exact : atIdx q11EdgeS002G023082E0AtanReduced = q11EdgeS002G023082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G023082E0AtanReduced = N3.frac (910855274550000000000) (12027247438792449858209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12027247438792449858209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12027247438792449858208 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (910855274550000000000 : Int) * 8 < (1 : Int) * 12027247438792449858209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4740405242392449858208 rfl
  have hBridge13 : q11EdgeS002G023082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082E0AtanIndex]
theorem q11EdgeS002G023082E0AtanRatio_exact : (q11EdgeS002G023082E0AtanReduced - (q11EdgeS002G023082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082E0AtanReduced * ((q11EdgeS002G023082E0AtanIndex : Rat) / 4)) = q11EdgeS002G023082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G023082E0AtanReduced = N3.frac (910855274550000000000) (12027247438792449858209) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12027247438792449858209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12027247438792449858209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((910855274550000000000 : Int) * 1 - (0 : Int) * 12027247438792449858209) * (12027247438792449858209 : Int) = (910855274550000000000 : Int) * 12027247438792449858209 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082E0AtanReduced - ((q11EdgeS002G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (910855274550000000000) (12027247438792449858209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12027247438792449858209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (910855274550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12027247438792449858209 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082E0AtanReduced * ((q11EdgeS002G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082E0AtanReduced * ((q11EdgeS002G023082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12027247438792449858209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12027247438792449858209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (910855274550000000000 : Int) * 1 * (12027247438792449858209 : Int) = (910855274550000000000 : Int) * 12027247438792449858209 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082E0AtanReduced - ((q11EdgeS002G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082E0AtanReduced * ((q11EdgeS002G023082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (910855274550000000000) (12027247438792449858209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082E0AtanRatio = N3.frac (910855274550000000000) (12027247438792449858209) := rfl
  have hInt35 : (12027247438792449858209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12027247438792449858209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (910855274550000000000 : Int) * 12027247438792449858209 = (910855274550000000000 : Int) * 12027247438792449858209 := rfl
  have hBridge38 : ((q11EdgeS002G023082E0AtanReduced - ((q11EdgeS002G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082E0AtanReduced * ((q11EdgeS002G023082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082E0AtanDown_exact : rdn q11EdgeS002G023082E0AtanRatio = q11EdgeS002G023082E0AtanDown := by
  have hBridge1 : q11EdgeS002G023082E0AtanRatio = N3.frac (910855274550000000000) (12027247438792449858209) := rfl
  have hInt2 : 0 < (12027247438792449858209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83268925054 : Int) * 12027247438792449858209 ≤ (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2103926396541852331714 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 < ((83268925054 : Int)+1) * 12027247438792449858209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9923321042250597526494 rfl
  have hBridge5 : (rdn q11EdgeS002G023082E0AtanRatio) = N3.frac (83268925054) 1099511627776 := root129_rdn_cert (83268925054 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83268925054 : Int) * 549755813888 = (41634462527 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082E0AtanRatio) = q11EdgeS002G023082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082E0AtanUp_exact : rup q11EdgeS002G023082E0AtanRatio = q11EdgeS002G023082E0AtanUp := by
  have hBridge1 : q11EdgeS002G023082E0AtanRatio = N3.frac (910855274550000000000) (12027247438792449858209) := rfl
  have hInt2 : 0 < (12027247438792449858209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83268925055 : Int)-1) * 12027247438792449858209 < (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103926396541852331713 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 ≤ (83268925055 : Int) * 12027247438792449858209 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9923321042250597526495 rfl
  have hBridge5 : (rup q11EdgeS002G023082E0AtanRatio) = N3.frac (83268925055) 1099511627776 := root129_rup_cert (83268925055 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082E0AtanUp = N3.frac (83268925055) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83268925055 : Int) * 1099511627776 = (83268925055 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082E0AtanRatio) = q11EdgeS002G023082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082E0AtanH0 : Rat := ((1245877306138355371847031434644133249337869923352500274831733049986226585793054906254698756222301864458959478287565690451 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G023082E0AtanH1 : Rat := ((1371992098146533540104285864374632241491620320560817751437265839972640511850172887606008264224301 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G023082E0AtanH2 : Rat := ((2721944505506253959651873723164820201593325977196769767926198703429143891 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G023082E0AtanH3 : Rat := ((9002890642914021772603632704641399348621409996095 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G023082E0AtanH4 : Rat := ((3308945147711020725410423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G023082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082E0AtanP1 : Rat := ((1733428469912167225729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G023082E0AtanP2 : Rat := ((3004774260302037236966844805496140439581441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G023082E0AtanP3 : Rat := ((5208561248466824486218045399002676896576553309633798578926095489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G023082E0AtanP4 : Rat := ((9028668355373655030490217982453584606719610793010196511439772546316075507323271636481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G023082E0AtanP5 : Rat := ((15650550772599758128185206855137733072315095920426347748652942527318037691791689795566339288997747558219649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G023082E0AtanP6 : Rat := ((27129110279030285361283567788032823522222801773692582586270894346238456334162938945433362937860620967914584294898482138746149121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G023082E0AtanH6_exact : hsum (-q11EdgeS002G023082E0AtanDown ^ 2) 6 0 = q11EdgeS002G023082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge8 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (-1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082E0AtanH5_exact : hsum (-q11EdgeS002G023082E0AtanDown ^ 2) 5 1 = q11EdgeS002G023082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge8 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (-1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1733428469912167225729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH6)) = q11EdgeS002G023082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E0AtanDown ^ 2) 5 0 q11EdgeS002G023082E0AtanH6 q11EdgeS002G023082E0AtanH5 q11EdgeS002G023082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_852f98d9f0741b00 : q11EdgeS002G023082E0AtanH4 = N3.frac (3308945147711020725410423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanH4_exact : hsum (-q11EdgeS002G023082E0AtanDown ^ 2) 4 2 = q11EdgeS002G023082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge8 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (-1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E0AtanH4 = N3.frac (3308945147711020725410423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_852f98d9f0741b00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1733428469912167225729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1733428469912167225729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH5) = N3.frac (-1733428469912167225729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1733428469912167225729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308945147711020725410423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH5)) = N3.frac (3308945147711020725410423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308945147711020725410423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308945147711020725410423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH5)) = q11EdgeS002G023082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E0AtanDown ^ 2) 4 1 q11EdgeS002G023082E0AtanH5 q11EdgeS002G023082E0AtanH4 q11EdgeS002G023082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c5640ced46c4f8af : q11EdgeS002G023082E0AtanH3 = N3.frac (9002890642914021772603632704641399348621409996095) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanH3_exact : hsum (-q11EdgeS002G023082E0AtanDown ^ 2) 3 3 = q11EdgeS002G023082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge8 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (-1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E0AtanH3 = N3.frac (9002890642914021772603632704641399348621409996095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5640ced46c4f8af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E0AtanH4 = N3.frac (3308945147711020725410423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_852f98d9f0741b00
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1733428469912167225729 : Int) * (3308945147711020725410423 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5735819724420004825952456827228833642810373367 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH4) = N3.frac (-5735819724420004825952456827228833642810373367) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5735819724420004825952456827228833642810373367 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9002890642914021772603632704641399348621409996095 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH4)) = N3.frac (9002890642914021772603632704641399348621409996095) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9002890642914021772603632704641399348621409996095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9002890642914021772603632704641399348621409996095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH4)) = q11EdgeS002G023082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E0AtanDown ^ 2) 3 2 q11EdgeS002G023082E0AtanH4 q11EdgeS002G023082E0AtanH3 q11EdgeS002G023082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f60e14455aeccd79 : q11EdgeS002G023082E0AtanH2 = N3.frac (2721944505506253959651873723164820201593325977196769767926198703429143891) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanH2_exact : hsum (-q11EdgeS002G023082E0AtanDown ^ 2) 2 4 = q11EdgeS002G023082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge8 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (-1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E0AtanH2 = N3.frac (2721944505506253959651873723164820201593325977196769767926198703429143891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f60e14455aeccd79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E0AtanH3 = N3.frac (9002890642914021772603632704641399348621409996095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c5640ced46c4f8af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1733428469912167225729 : Int) * (9002890642914021772603632704641399348621409996095 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2229409564561860034457919659376375515462635156540661583632177839075465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH3) = N3.frac (-2229409564561860034457919659376375515462635156540661583632177839075465) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2229409564561860034457919659376375515462635156540661583632177839075465 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2721944505506253959651873723164820201593325977196769767926198703429143891 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH3)) = N3.frac (2721944505506253959651873723164820201593325977196769767926198703429143891) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2721944505506253959651873723164820201593325977196769767926198703429143891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2721944505506253959651873723164820201593325977196769767926198703429143891 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH3)) = q11EdgeS002G023082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E0AtanDown ^ 2) 2 3 q11EdgeS002G023082E0AtanH3 q11EdgeS002G023082E0AtanH2 q11EdgeS002G023082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_85fc8b865e5ef64a : q11EdgeS002G023082E0AtanH1 = N3.frac (1371992098146533540104285864374632241491620320560817751437265839972640511850172887606008264224301) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanH1_exact : hsum (-q11EdgeS002G023082E0AtanDown ^ 2) 1 5 = q11EdgeS002G023082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge8 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (-1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E0AtanH1 = N3.frac (1371992098146533540104285864374632241491620320560817751437265839972640511850172887606008264224301) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_85fc8b865e5ef64a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E0AtanH2 = N3.frac (2721944505506253959651873723164820201593325977196769767926198703429143891) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f60e14455aeccd79
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1733428469912167225729 : Int) * (2721944505506253959651873723164820201593325977196769767926198703429143891 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-4718296099365536439380469679961894873404078614368604192663321319024545781880591900979018371539 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH2) = N3.frac (-4718296099365536439380469679961894873404078614368604192663321319024545781880591900979018371539) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-4718296099365536439380469679961894873404078614368604192663321319024545781880591900979018371539 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371992098146533540104285864374632241491620320560817751437265839972640511850172887606008264224301 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH2)) = N3.frac (1371992098146533540104285864374632241491620320560817751437265839972640511850172887606008264224301) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371992098146533540104285864374632241491620320560817751437265839972640511850172887606008264224301 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371992098146533540104285864374632241491620320560817751437265839972640511850172887606008264224301 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH2)) = q11EdgeS002G023082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E0AtanDown ^ 2) 1 4 q11EdgeS002G023082E0AtanH2 q11EdgeS002G023082E0AtanH1 q11EdgeS002G023082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e2174acad339363c : q11EdgeS002G023082E0AtanH0 = N3.frac (1245877306138355371847031434644133249337869923352500274831733049986226585793054906254698756222301864458959478287565690451) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanH0_exact : hsum (-q11EdgeS002G023082E0AtanDown ^ 2) 0 6 = q11EdgeS002G023082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge8 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (-1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E0AtanH0 = N3.frac (1245877306138355371847031434644133249337869923352500274831733049986226585793054906254698756222301864458959478287565690451) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e2174acad339363c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E0AtanH1 = N3.frac (1371992098146533540104285864374632241491620320560817751437265839972640511850172887606008264224301) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_85fc8b865e5ef64a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1733428469912167225729 : Int) * (1371992098146533540104285864374632241491620320560817751437265839972640511850172887606008264224301 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2378250163421729597968555728416436007056216735845075608868885060277879927976725914905198732452263041794496445354240429 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH1) = N3.frac (-2378250163421729597968555728416436007056216735845075608868885060277879927976725914905198732452263041794496445354240429) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2378250163421729597968555728416436007056216735845075608868885060277879927976725914905198732452263041794496445354240429 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245877306138355371847031434644133249337869923352500274831733049986226585793054906254698756222301864458959478287565690451 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH1)) = N3.frac (1245877306138355371847031434644133249337869923352500274831733049986226585793054906254698756222301864458959478287565690451) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245877306138355371847031434644133249337869923352500274831733049986226585793054906254698756222301864458959478287565690451 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245877306138355371847031434644133249337869923352500274831733049986226585793054906254698756222301864458959478287565690451 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082E0AtanDown ^ 2)) * q11EdgeS002G023082E0AtanH1)) = q11EdgeS002G023082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E0AtanDown ^ 2) 0 5 q11EdgeS002G023082E0AtanH1 q11EdgeS002G023082E0AtanH0 q11EdgeS002G023082E0AtanH1_exact hBridge33
theorem q11EdgeS002G023082E0AtanP0_exact : (q11EdgeS002G023082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G023082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_632b6699952f9b2d : q11EdgeS002G023082E0AtanP1 = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanP1_exact : (q11EdgeS002G023082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G023082E0AtanP1 = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_632b6699952f9b2d
  have hBridge2 : q11EdgeS002G023082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge10 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1733428469912167225729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E0AtanP0 * (q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1733428469912167225729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1733428469912167225729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E0AtanP0 * (q11EdgeS002G023082E0AtanDown ^ 2)) = q11EdgeS002G023082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0AtanDown ^ 2) 0 q11EdgeS002G023082E0AtanP0 q11EdgeS002G023082E0AtanP1 q11EdgeS002G023082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_016d3ab41f616015 : q11EdgeS002G023082E0AtanP2 = N3.frac (3004774260302037236966844805496140439581441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanP2_exact : (q11EdgeS002G023082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G023082E0AtanP2 = N3.frac (3004774260302037236966844805496140439581441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_016d3ab41f616015
  have hBridge2 : q11EdgeS002G023082E0AtanP1 = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_632b6699952f9b2d
  have hBridge3 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge10 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1733428469912167225729 : Int) * (1733428469912167225729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3004774260302037236966844805496140439581441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E0AtanP1 * (q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (3004774260302037236966844805496140439581441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3004774260302037236966844805496140439581441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3004774260302037236966844805496140439581441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E0AtanP1 * (q11EdgeS002G023082E0AtanDown ^ 2)) = q11EdgeS002G023082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0AtanDown ^ 2) 1 q11EdgeS002G023082E0AtanP1 q11EdgeS002G023082E0AtanP2 q11EdgeS002G023082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_646da3ab0b17a78e : q11EdgeS002G023082E0AtanP3 = N3.frac (5208561248466824486218045399002676896576553309633798578926095489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanP3_exact : (q11EdgeS002G023082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G023082E0AtanP3 = N3.frac (5208561248466824486218045399002676896576553309633798578926095489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_646da3ab0b17a78e
  have hBridge2 : q11EdgeS002G023082E0AtanP2 = N3.frac (3004774260302037236966844805496140439581441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_016d3ab41f616015
  have hBridge3 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge10 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3004774260302037236966844805496140439581441 : Int) * (1733428469912167225729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5208561248466824486218045399002676896576553309633798578926095489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E0AtanP2 * (q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (5208561248466824486218045399002676896576553309633798578926095489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5208561248466824486218045399002676896576553309633798578926095489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5208561248466824486218045399002676896576553309633798578926095489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E0AtanP2 * (q11EdgeS002G023082E0AtanDown ^ 2)) = q11EdgeS002G023082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0AtanDown ^ 2) 2 q11EdgeS002G023082E0AtanP2 q11EdgeS002G023082E0AtanP3 q11EdgeS002G023082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6bbdb1f1d12ccb96 : q11EdgeS002G023082E0AtanP4 = N3.frac (9028668355373655030490217982453584606719610793010196511439772546316075507323271636481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanP4_exact : (q11EdgeS002G023082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G023082E0AtanP4 = N3.frac (9028668355373655030490217982453584606719610793010196511439772546316075507323271636481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6bbdb1f1d12ccb96
  have hBridge2 : q11EdgeS002G023082E0AtanP3 = N3.frac (5208561248466824486218045399002676896576553309633798578926095489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_646da3ab0b17a78e
  have hBridge3 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge10 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5208561248466824486218045399002676896576553309633798578926095489 : Int) * (1733428469912167225729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9028668355373655030490217982453584606719610793010196511439772546316075507323271636481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E0AtanP3 * (q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (9028668355373655030490217982453584606719610793010196511439772546316075507323271636481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9028668355373655030490217982453584606719610793010196511439772546316075507323271636481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9028668355373655030490217982453584606719610793010196511439772546316075507323271636481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E0AtanP3 * (q11EdgeS002G023082E0AtanDown ^ 2)) = q11EdgeS002G023082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0AtanDown ^ 2) 3 q11EdgeS002G023082E0AtanP3 q11EdgeS002G023082E0AtanP4 q11EdgeS002G023082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01a24e698cb8444b : q11EdgeS002G023082E0AtanP5 = N3.frac (15650550772599758128185206855137733072315095920426347748652942527318037691791689795566339288997747558219649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanP5_exact : (q11EdgeS002G023082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G023082E0AtanP5 = N3.frac (15650550772599758128185206855137733072315095920426347748652942527318037691791689795566339288997747558219649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_01a24e698cb8444b
  have hBridge2 : q11EdgeS002G023082E0AtanP4 = N3.frac (9028668355373655030490217982453584606719610793010196511439772546316075507323271636481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6bbdb1f1d12ccb96
  have hBridge3 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge10 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9028668355373655030490217982453584606719610793010196511439772546316075507323271636481 : Int) * (1733428469912167225729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (15650550772599758128185206855137733072315095920426347748652942527318037691791689795566339288997747558219649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E0AtanP4 * (q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (15650550772599758128185206855137733072315095920426347748652942527318037691791689795566339288997747558219649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15650550772599758128185206855137733072315095920426347748652942527318037691791689795566339288997747558219649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (15650550772599758128185206855137733072315095920426347748652942527318037691791689795566339288997747558219649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E0AtanP4 * (q11EdgeS002G023082E0AtanDown ^ 2)) = q11EdgeS002G023082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0AtanDown ^ 2) 4 q11EdgeS002G023082E0AtanP4 q11EdgeS002G023082E0AtanP5 q11EdgeS002G023082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_09e1e17a55e4842f : q11EdgeS002G023082E0AtanP6 = N3.frac (27129110279030285361283567788032823522222801773692582586270894346238456334162938945433362937860620967914584294898482138746149121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanP6_exact : (q11EdgeS002G023082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G023082E0AtanP6 = N3.frac (27129110279030285361283567788032823522222801773692582586270894346238456334162938945433362937860620967914584294898482138746149121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_09e1e17a55e4842f
  have hBridge2 : q11EdgeS002G023082E0AtanP5 = N3.frac (15650550772599758128185206855137733072315095920426347748652942527318037691791689795566339288997747558219649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_01a24e698cb8444b
  have hBridge3 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41634462527 : Int) * (41634462527 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733428469912167225729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E0AtanDown ^ 2) = (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanDown) := pow_two q11EdgeS002G023082E0AtanDown
  have hBridge10 : (q11EdgeS002G023082E0AtanDown ^ 2) = N3.frac (1733428469912167225729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15650550772599758128185206855137733072315095920426347748652942527318037691791689795566339288997747558219649 : Int) * (1733428469912167225729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (27129110279030285361283567788032823522222801773692582586270894346238456334162938945433362937860620967914584294898482138746149121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E0AtanP5 * (q11EdgeS002G023082E0AtanDown ^ 2)) = N3.frac (27129110279030285361283567788032823522222801773692582586270894346238456334162938945433362937860620967914584294898482138746149121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27129110279030285361283567788032823522222801773692582586270894346238456334162938945433362937860620967914584294898482138746149121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (27129110279030285361283567788032823522222801773692582586270894346238456334162938945433362937860620967914584294898482138746149121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E0AtanP5 * (q11EdgeS002G023082E0AtanDown ^ 2)) = q11EdgeS002G023082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E0AtanDown ^ 2) 5 q11EdgeS002G023082E0AtanP5 q11EdgeS002G023082E0AtanP6 q11EdgeS002G023082E0AtanP5_exact hBridge19
def q11EdgeS002G023082E0AtanSeries : QI := ⟨((203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079 : Rat) / (6435 * 2 ^ 507)), ((203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G023082E0AtanShifted : QI := ⟨((203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079 : Rat) / (6435 * 2 ^ 507)), ((203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G023082E0AtanPositive : QI := ⟨((76893218397695547036593798781912631842579899436503689235968099819095911870424273534663660454843579976162012627645378344252080082569438491511905407108203634209389542871603 : Rat) / (122737884521484375 * 2 ^ 507)), ((76893218397742340436939018837416037405965767050062037145594187356687055468221702914231188182755368759762439036382550450464851659701673880827953035924517671775590337244621 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS002G023082E0AtanValue : QI := ⟨((821999274997 : Rat) / 549755813888), ((410999637499 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c0f34c45e4a3eb0a : q11EdgeS002G023082E0AtanSeries.lo = N3.frac (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb0eee7b5f6e2dcf : q11EdgeS002G023082E0AtanSeries.hi = N3.frac (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanSeries_exact : atser q11EdgeS002G023082E0AtanRatio = q11EdgeS002G023082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082E0AtanRatio q11EdgeS002G023082E0AtanDown q11EdgeS002G023082E0AtanUp q11EdgeS002G023082E0AtanH0 q11EdgeS002G023082E0AtanP6 q11EdgeS002G023082E0AtanSeries
    q11EdgeS002G023082E0AtanDown_exact q11EdgeS002G023082E0AtanUp_exact q11EdgeS002G023082E0AtanH0_exact q11EdgeS002G023082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E0AtanDown = N3.frac (41634462527) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082E0AtanUp = N3.frac (83268925055) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082E0AtanH0 = N3.frac (1245877306138355371847031434644133249337869923352500274831733049986226585793054906254698756222301864458959478287565690451) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e2174acad339363c
  have hBridge7 : q11EdgeS002G023082E0AtanP6 = N3.frac (27129110279030285361283567788032823522222801773692582586270894346238456334162938945433362937860620967914584294898482138746149121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_09e1e17a55e4842f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (41634462527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41634462527 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (41634462527 : Int) * (1245877306138355371847031434644133249337869923352500274831733049986226585793054906254698756222301864458959478287565690451 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (51871432015657063806574381041882215349952292885820034904238990900118968652332095071314753283610935057498781528175123869133041229677 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanH0) = N3.frac (51871432015657063806574381041882215349952292885820034904238990900118968652332095071314753283610935057498781528175123869133041229677) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41634462527 : Int) * (27129110279030285361283567788032823522222801773692582586270894346238456334162938945433362937860620967914584294898482138746149121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1129505925303136929772477359691716869981989392191752964105948295329241173651032671435834247011948653237590229162733571874805360343828488767 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanP6) = N3.frac (1129505925303136929772477359691716869981989392191752964105948295329241173651032671435834247011948653237590229162733571874805360343828488767) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1129505925303136929772477359691716869981989392191752964105948295329241173651032671435834247011948653237590229162733571874805360343828488767 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1129505925303136929772477359691716869981989392191752964105948295329241173651032671435834247011948653237590229162733571874805360343828488767 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanP6) / (13 : Rat)) = N3.frac (1129505925303136929772477359691716869981989392191752964105948295329241173651032671435834247011948653237590229162733571874805360343828488767) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((51871432015657063806574381041882215349952292885820034904238990900118968652332095071314753283610935057498781528175123869133041229677 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1129505925303136929772477359691716869981989392191752964105948295329241173651032671435834247011948653237590229162733571874805360343828488767 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanH0) - ((q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanP6) / (13 : Rat))) = N3.frac (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((51871432015657063806574381041882215349952292885820034904238990900118968652332095071314753283610935057498781528175123869133041229677 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1129505925303136929772477359691716869981989392191752964105948295329241173651032671435834247011948653237590229162733571874805360343828488767 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (203803318758366938547787300257389149890103836566090104004253240943148208807863790417915714818535314088466600094887099387104524671188134479326063485772691409 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanH0) + ((q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanP6) / (13 : Rat))) = N3.frac (203803318758366938547787300257389149890103836566090104004253240943148208807863790417915714818535314088466600094887099387104524671188134479326063485772691409) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((83268925055 : Int) * 549755813888 - (41634462527 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G023082E0AtanUp - q11EdgeS002G023082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((203803318758366938547787300257389149890103836566090104004253240943148208807863790417915714818535314088466600094887099387104524671188134479326063485772691409 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanH0) + ((q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G023082E0AtanUp - q11EdgeS002G023082E0AtanDown)) = N3.frac (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082E0AtanSeries.lo = N3.frac (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0f34c45e4a3eb0a
  have hBridge52 : q11EdgeS002G023082E0AtanSeries.hi = N3.frac (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb0eee7b5f6e2dcf
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanH0) - ((q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanP6) / (13 : Rat))) = q11EdgeS002G023082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanH0) + ((q11EdgeS002G023082E0AtanDown * q11EdgeS002G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G023082E0AtanUp - q11EdgeS002G023082E0AtanDown)) = q11EdgeS002G023082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a8e5fbab407602ba : q11EdgeS002G023082E0AtanShifted.lo = N3.frac (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f09ff2f88e446761 : q11EdgeS002G023082E0AtanShifted.hi = N3.frac (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanShifted_exact : atanS q11EdgeS002G023082E0AtanReduced = q11EdgeS002G023082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082E0AtanReduced q11EdgeS002G023082E0AtanRatio q11EdgeS002G023082E0AtanIndex q11EdgeS002G023082E0AtanSeries q11EdgeS002G023082E0AtanShifted
    q11EdgeS002G023082E0AtanIndex_exact q11EdgeS002G023082E0AtanRatio_exact q11EdgeS002G023082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E0AtanSeries.lo = N3.frac (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0f34c45e4a3eb0a
  have hBridge5 : q11EdgeS002G023082E0AtanSeries.hi = N3.frac (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb0eee7b5f6e2dcf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082E0AtanSeries.lo) = N3.frac (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082E0AtanSeries.hi) = N3.frac (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082E0AtanShifted.lo = N3.frac (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8e5fbab407602ba
  have hBridge17 : q11EdgeS002G023082E0AtanShifted.hi = N3.frac (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f09ff2f88e446761
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082E0AtanSeries.lo) = q11EdgeS002G023082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082E0AtanSeries.hi) = q11EdgeS002G023082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d541ebcb958d0ca7 : q11EdgeS002G023082E0AtanPositive.lo = N3.frac (76893218397695547036593798781912631842579899436503689235968099819095911870424273534663660454843579976162012627645378344252080082569438491511905407108203634209389542871603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e51e4d5b239e321 : q11EdgeS002G023082E0AtanPositive.hi = N3.frac (76893218397742340436939018837416037405965767050062037145594187356687055468221702914231188182755368759762439036382550450464851659701673880827953035924517671775590337244621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E0AtanPositive_exact : atanP q11EdgeS002G023082E0AtanMagnitude = q11EdgeS002G023082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082E0AtanMagnitude q11EdgeS002G023082E0AtanReduced q11EdgeS002G023082E0AtanShifted q11EdgeS002G023082E0AtanPositive
    q11EdgeS002G023082E0AtanReduced_exact q11EdgeS002G023082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E0AtanMagnitude = N3.frac (12027247438792449858209) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (1 : Int) * 910855274550000000000 < (12027247438792449858209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11116392164242449858208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082E0AtanShifted.lo = N3.frac (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8e5fbab407602ba
  have hBridge24 : q11EdgeS002G023082E0AtanShifted.hi = N3.frac (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f09ff2f88e446761
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (203803318760819142151459591518246154061700397256701948370470170796148535350245292754256680610219172703360834815884839414175600308191577804948160667895003089 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76893218397695547036593798781912631842579899436503689235968099819095911870424273534663660454843579976162012627645378344252080082569438491511905407108203634209389542871603 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082E0AtanShifted.hi) = N3.frac (76893218397695547036593798781912631842579899436503689235968099819095911870424273534663660454843579976162012627645378344252080082569438491511905407108203634209389542871603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (203803318758365820336921250151828675137517741766388821834754971107713743919051414469153800296190592612562058265720394172777653564951978422019323095568812079 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76893218397742340436939018837416037405965767050062037145594187356687055468221702914231188182755368759762439036382550450464851659701673880827953035924517671775590337244621 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082E0AtanShifted.lo) = N3.frac (76893218397742340436939018837416037405965767050062037145594187356687055468221702914231188182755368759762439036382550450464851659701673880827953035924517671775590337244621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082E0AtanPositive.lo = N3.frac (76893218397695547036593798781912631842579899436503689235968099819095911870424273534663660454843579976162012627645378344252080082569438491511905407108203634209389542871603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d541ebcb958d0ca7
  have hBridge46 : q11EdgeS002G023082E0AtanPositive.hi = N3.frac (76893218397742340436939018837416037405965767050062037145594187356687055468221702914231188182755368759762439036382550450464851659701673880827953035924517671775590337244621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e51e4d5b239e321
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (76893218397695547036593798781912631842579899436503689235968099819095911870424273534663660454843579976162012627645378344252080082569438491511905407108203634209389542871603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76893218397695547036593798781912631842579899436503689235968099819095911870424273534663660454843579976162012627645378344252080082569438491511905407108203634209389542871603 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082E0AtanShifted.hi) = q11EdgeS002G023082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (76893218397742340436939018837416037405965767050062037145594187356687055468221702914231188182755368759762439036382550450464851659701673880827953035924517671775590337244621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76893218397742340436939018837416037405965767050062037145594187356687055468221702914231188182755368759762439036382550450464851659701673880827953035924517671775590337244621 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082E0AtanShifted.lo) = q11EdgeS002G023082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082E0AtanValue_exact : atanI q11EdgeS002G023082E0AtanArgument = q11EdgeS002G023082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082E0AtanArgument q11EdgeS002G023082E0AtanMagnitude q11EdgeS002G023082E0AtanPositive q11EdgeS002G023082E0AtanValue
    q11EdgeS002G023082E0AtanMagnitude_exact q11EdgeS002G023082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E0AtanArgument = N3.frac (12027247438792449858209) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (0 : Int) * 910855274550000000000 ≤ (12027247438792449858209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027247438792449858209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082E0AtanPositive.lo = N3.frac (76893218397695547036593798781912631842579899436503689235968099819095911870424273534663660454843579976162012627645378344252080082569438491511905407108203634209389542871603) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d541ebcb958d0ca7
  have hBridge10 : q11EdgeS002G023082E0AtanPositive.hi = N3.frac (76893218397742340436939018837416037405965767050062037145594187356687055468221702914231188182755368759762439036382550450464851659701673880827953035924517671775590337244621) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e51e4d5b239e321
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1643998549994 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (76893218397695547036593798781912631842579899436503689235968099819095911870424273534663660454843579976162012627645378344252080082569438491511905407108203634209389542871603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37581174973212177330833866620123633867744076161894962151331007251959758126669778677943822998656583130863016315458425457352300179659575428161612592966375106028751896444928 rfl
  have hInt13 : (76893218397695547036593798781912631842579899436503689235968099819095911870424273534663660454843579976162012627645378344252080082569438491511905407108203634209389542871603 : Int) * 1099511627776 < ((1643998549994 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13845261945273352292054013504597070586636030201110706599462400838124765749951512241670051620770158205235508617063178685578151592490748068660089250387224893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS002G023082E0AtanPositive.lo) = N3.frac (1643998549994) 1099511627776 := root129_rdn_cert (1643998549994 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1643998549996 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (76893218397742340436939018837416037405965767050062037145594187356687055468221702914231188182755368759762439036382550450464851659701673880827953035924517671775590337244621 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37604625837473591275416504605292575190943607465195741371643486337487859686746654786635663175633696433070502444003660687552719315989859609910402298425023887170034410192895 rfl
  have hInt17 : (76893218397742340436939018837416037405965767050062037145594187356687055468221702914231188182755368759762439036382550450464851659701673880827953035924517671775590337244621 : Int) * 1099511627776 ≤ (1643998549996 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13821811081011938347471375519428129263436498897809927379149921752596664189874636132978211443793044903028022488517943455377732456160463886911299544928576112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS002G023082E0AtanPositive.hi) = N3.frac (1643998549996) 1099511627776 := root129_rup_cert (1643998549996 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082E0AtanValue.lo = N3.frac (821999274997) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G023082E0AtanValue.hi = N3.frac (410999637499) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643998549994 : Int) * 549755813888 = (821999274997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082E0AtanPositive.lo) = q11EdgeS002G023082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643998549996 : Int) * 274877906944 = (410999637499 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082E0AtanPositive.hi) = q11EdgeS002G023082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082E0 : EV := ⟨⟨((-8197322059 : Rat) / 274877906944), ((-16394643949 : Rat) / 549755813888)⟩, ⟨((240322438117 : Rat) / 274877906944), ((961289752609 : Rat) / 1099511627776)⟩, ⟨((821999274997 : Rat) / 549755813888), ((410999637499 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G023082E0AtU_exact : edge q11EdgeS002G023082E0U q11EdgeS002G023082Y = q11EdgeS002G023082E0 := by
  refine q11Edge082_exact q11EdgeS002G023082E0U q11EdgeS002G023082Y q11EdgeS002G023082E0LogArgument q11EdgeS002G023082E0AtanArgument q11EdgeS002G023082E0LogValue q11EdgeS002G023082E0AtanValue q11EdgeS002G023082E0
    q11EdgeS002G023082E0LogArgument_exact q11EdgeS002G023082E0AtanArgument_exact q11EdgeS002G023082E0LogValue_exact q11EdgeS002G023082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E0U = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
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
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (12027247438792449858209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12027247438792449858209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082E0LogValue.lo = N3.frac (240322438117) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G023082E0LogValue.hi = N3.frac (961289752609) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (240322438117 : Int) * (274877906944 : Int) = (240322438117 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.lo) = N3.frac (240322438117) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (961289752609 : Int) * (1099511627776 : Int) = (961289752609 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.hi) = N3.frac (961289752609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082E0AtanValue.lo = N3.frac (821999274997) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G023082E0AtanValue.hi = N3.frac (410999637499) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((240322438117 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-34555468827 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.lo) - (1 : Rat)) = N3.frac (-34555468827) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1383087098484012198038884843520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12027247438792449858209 : Int) * (-34555468827 : Int) * (1383087098484012198038884843520000 : Int) = (-415607173945808091598301669550843 : Int) * 5031641552646805205000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.lo) - (1 : Rat))) = N3.frac (-415607173945808091598301669550843) (1383087098484012198038884843520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (821999274997 : Int) * (4322147182762538118871515136 : Int) = (1169878711417645914728671875 : Int) * 1006328310529361041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082E0AtanValue.lo) = N3.frac (1169878711417645914728671875) (4322147182762538118871515136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1383087098484012198038884843520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1383087098484012198038884843520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-415607173945808091598301669550843 : Int) * 4322147182762538118871515136 + (1169878711417645914728671875 : Int) * 1383087098484012198038884843520000) * (1383087098484012198038884843520000 : Int) = (-41245986292161398885126669550843 : Int) * 1383087098484012198038884843520000 * 4322147182762538118871515136 := rfl
  have hBridge57 : ((q11EdgeS002G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E0AtanValue.lo)) = N3.frac (-41245986292161398885126669550843) (1383087098484012198038884843520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((961289752609 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-138221875167 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.hi) - (1 : Rat)) = N3.frac (-138221875167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12027247438792449858209 : Int) * (-138221875167 : Int) * (5532348393936048792155539374080000 : Int) = (-1662428694087390477523471248195903 : Int) * 5031641552646805205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1662428694087390477523471248195903) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2161073591381269059435757568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (410999637499 : Int) * (2161073591381269059435757568 : Int) = (584939355709534563047578125 : Int) * 1006328310529361041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082E0AtanValue.hi) = N3.frac (584939355709534563047578125) (2161073591381269059435757568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2161073591381269059435757568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1662428694087390477523471248195903 : Int) * 2161073591381269059435757568 + (584939355709534563047578125 : Int) * 5532348393936048792155539374080000) * (5532348393936048792155539374080000 : Int) = (-164983943470981996121671248195903 : Int) * 5532348393936048792155539374080000 * 2161073591381269059435757568 := rfl
  have hBridge77 : ((q11EdgeS002G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E0AtanValue.hi)) = N3.frac (-164983943470981996121671248195903) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1383087098484012198038884843520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-32789288236 : Int) * 1383087098484012198038884843520000 ≤ (-41245986292161398885126669550843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364232201738052996391995107704832 rfl
  have hInt80 : (-41245986292161398885126669550843 : Int) * 1099511627776 < ((-32789288236 : Int)+1) * 1383087098484012198038884843520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1018854896745959201646889735815167 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E0AtanValue.lo))) = N3.frac (-32789288236) 1099511627776 := root129_rdn_cert (-32789288236 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5532348393936048792155539374080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-32789287898 : Int)-1) * 5532348393936048792155539374080000 < (-164983943470981996121671248195903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3656387663570720270924367393718271 rfl
  have hInt84 : (-164983943470981996121671248195903 : Int) * 1099511627776 ≤ (-32789287898 : Int) * 5532348393936048792155539374080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1875960730365328521231171980361728 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E0AtanValue.hi))) = N3.frac (-32789287898) 1099511627776 := root129_rup_cert (-32789287898 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082E0.g.lo = N3.frac (-8197322059) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-32789288236 : Int) * 274877906944 = (-8197322059 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E0AtanValue.lo))) = q11EdgeS002G023082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082E0.g.hi = N3.frac (-16394643949) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-32789287898 : Int) * 549755813888 = (-16394643949 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E0AtanValue.hi))) = q11EdgeS002G023082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082E0.l.lo = N3.frac (240322438117) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (240322438117 : Int) * 274877906944 = (240322438117 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.lo) = q11EdgeS002G023082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082E0.l.hi = N3.frac (961289752609) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (961289752609 : Int) * 1099511627776 = (961289752609 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E0LogValue.hi) = q11EdgeS002G023082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082E0.a.lo = N3.frac (821999274997) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (821999274997 : Int) * 549755813888 = (821999274997 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G023082E0AtanValue.lo = q11EdgeS002G023082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082E0.a.hi = N3.frac (410999637499) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (410999637499 : Int) * 274877906944 = (410999637499 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G023082E0AtanValue.hi = q11EdgeS002G023082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082E0_exact : edge (q11EdgeS002G023082X) q11EdgeS002G023082Y = q11EdgeS002G023082E0 := by
  rw [q11EdgeS002G023082E0U_exact]
  exact q11EdgeS002G023082E0AtU_exact

end Li2Lean.P0.Q11Data
end
