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
def q11EdgeS002G023082F02U : Rat := ((24606351320409462870709 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082F02LogArgument : Rat := ((606302182634592072776192942814249255250162681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082F02AtanArgument : Rat := ((24606351320409462870709 : Rat) / 910855274550000000000)
theorem q11EdgeS002G023082F02U_exact : q11EdgeS002G023082X + frequencyEdge 2 = q11EdgeS002G023082F02U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 2 + (5 : Int) * 5031641552646805205000) * (5031641552646805205000 : Int) = (24606351320409462870709 : Int) * 5031641552646805205000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G023082X + frequencyEdge 2) = N3.frac (24606351320409462870709) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082F02U = N3.frac (24606351320409462870709) (5031641552646805205000) := rfl
  have hInt9 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24606351320409462870709 : Int) * 5031641552646805205000 = (24606351320409462870709 : Int) * 5031641552646805205000 := rfl
  have hBridge12 : (q11EdgeS002G023082X + frequencyEdge 2) = q11EdgeS002G023082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082F02LogArgument_exact : q11EdgeS002G023082F02U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082F02LogArgument := by
  have hBridge1 : q11EdgeS002G023082F02U = N3.frac (24606351320409462870709) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24606351320409462870709 : Int) * (24606351320409462870709 : Int) * (25317416714321952595474113293215092025000000 : Int) = (605472525303416516898490442814249255250162681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082F02U * q11EdgeS002G023082F02U) = N3.frac (605472525303416516898490442814249255250162681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02U ^ 2) = (q11EdgeS002G023082F02U * q11EdgeS002G023082F02U) := pow_two q11EdgeS002G023082F02U
  have hBridge8 : (q11EdgeS002G023082F02U ^ 2) = N3.frac (605472525303416516898490442814249255250162681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((605472525303416516898490442814249255250162681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (606302182634592072776192942814249255250162681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082F02U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (606302182634592072776192942814249255250162681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082F02LogArgument = N3.frac (606302182634592072776192942814249255250162681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (606302182634592072776192942814249255250162681 : Int) * 25317416714321952595474113293215092025000000 = (606302182634592072776192942814249255250162681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082F02U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082F02AtanArgument_exact : q11EdgeS002G023082F02U / q11EdgeS002G023082Y = q11EdgeS002G023082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G023082F02U = N3.frac (24606351320409462870709) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24606351320409462870709 : Int) * 1006328310529361041 * (910855274550000000000 : Int) = (24606351320409462870709 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082F02U / q11EdgeS002G023082Y) = N3.frac (24606351320409462870709) (910855274550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082F02AtanArgument = N3.frac (24606351320409462870709) (910855274550000000000) := rfl
  have hInt10 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24606351320409462870709 : Int) * 910855274550000000000 = (24606351320409462870709 : Int) * 910855274550000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082F02U / q11EdgeS002G023082Y) = q11EdgeS002G023082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082F02LogK : Int := 5
def q11EdgeS002G023082F02LogDown : Rat := ((822847947021 : Rat) / 1099511627776)
def q11EdgeS002G023082F02LogUp : Rat := ((411423973511 : Rat) / 549755813888)
def q11EdgeS002G023082F02LogY : Rat := ((-276663680755 : Rat) / 1922359574797)
theorem q11EdgeS002G023082F02LogK_exact : logRed q11EdgeS002G023082F02LogArgument = q11EdgeS002G023082F02LogK := by
  have hBridge1 : q11EdgeS002G023082F02LogArgument = N3.frac (606302182634592072776192942814249255250162681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10039795804006913338362422061439771035747721 : Int) * 606302182634592072776192942814249255250162681 + (-240433302412387768224591536176051913825389749 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082F02LogArgument.num = (606302182634592072776192942814249255250162681 : Int) ∧ q11EdgeS002G023082F02LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (10039795804006913338362422061439771035747721) (-240433302412387768224591536176051913825389749) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 606302182634592072776192942814249255250162681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (606302182634592072776192942814249255250162681 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 606302182634592072776192942814249255250162681 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25317416714321952595474113293215092025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25317416714321952595474113293215092025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25317416714321952595474113293215092025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (405078667429151241527585812691441472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (606302182634592072776192942814249255250162681 : Int) * 1 * (405078667429151241527585812691441472400000000 : Int) = (606302182634592072776192942814249255250162681 : Int) * 25317416714321952595474113293215092025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082F02LogArgument / pow2z (4 : Int)) = N3.frac (606302182634592072776192942814249255250162681) (405078667429151241527585812691441472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (405078667429151241527585812691441472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405078667429151241527585812691441472399999999 rfl
  have hInt41 : (4 : Int) * 405078667429151241527585812691441472400000000 < (606302182634592072776192942814249255250162681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198591878187171252218235577676981876150488042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G023082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G023082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 606302182634592072776192942814249255250162681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G023082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G023082F02LogDown_exact : rdn (q11EdgeS002G023082F02LogArgument / pow2z q11EdgeS002G023082F02LogK) = q11EdgeS002G023082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G023082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F02LogArgument = N3.frac (606302182634592072776192942814249255250162681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810157334858302483055171625382882944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606302182634592072776192942814249255250162681 : Int) * 1 * (810157334858302483055171625382882944800000000 : Int) = (606302182634592072776192942814249255250162681 : Int) * 25317416714321952595474113293215092025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F02LogArgument / pow2z q11EdgeS002G023082F02LogK) = N3.frac (606302182634592072776192942814249255250162681) (810157334858302483055171625382882944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810157334858302483055171625382882944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822847947021 : Int) * 810157334858302483055171625382882944800000000 ≤ (606302182634592072776192942814249255250162681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542932024923146070821956844467216034318227456 rfl
  have hInt18 : (606302182634592072776192942814249255250162681 : Int) * 1099511627776 < ((822847947021 : Int)+1) * 810157334858302483055171625382882944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267225309935156412233214780915666910481772543 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082F02LogArgument / pow2z q11EdgeS002G023082F02LogK)) = N3.frac (822847947021) 1099511627776 := root129_rdn_cert (822847947021 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082F02LogDown = N3.frac (822847947021) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822847947021 : Int) * 1099511627776 = (822847947021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082F02LogArgument / pow2z q11EdgeS002G023082F02LogK)) = q11EdgeS002G023082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082F02LogUp_exact : rup (q11EdgeS002G023082F02LogArgument / pow2z q11EdgeS002G023082F02LogK) = q11EdgeS002G023082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G023082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G023082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F02LogArgument = N3.frac (606302182634592072776192942814249255250162681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810157334858302483055171625382882944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606302182634592072776192942814249255250162681 : Int) * 1 * (810157334858302483055171625382882944800000000 : Int) = (606302182634592072776192942814249255250162681 : Int) * 25317416714321952595474113293215092025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F02LogArgument / pow2z q11EdgeS002G023082F02LogK) = N3.frac (606302182634592072776192942814249255250162681) (810157334858302483055171625382882944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810157334858302483055171625382882944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822847947022 : Int)-1) * 810157334858302483055171625382882944800000000 < (606302182634592072776192942814249255250162681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542932024923146070821956844467216034318227455 rfl
  have hInt18 : (606302182634592072776192942814249255250162681 : Int) * 1099511627776 ≤ (822847947022 : Int) * 810157334858302483055171625382882944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267225309935156412233214780915666910481772544 rfl
  have hBridge19 : (rup (q11EdgeS002G023082F02LogArgument / pow2z q11EdgeS002G023082F02LogK)) = N3.frac (822847947022) 1099511627776 := root129_rup_cert (822847947022 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082F02LogUp = N3.frac (411423973511) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822847947022 : Int) * 549755813888 = (411423973511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082F02LogArgument / pow2z q11EdgeS002G023082F02LogK)) = q11EdgeS002G023082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082F02LogY_exact : logCoordinate q11EdgeS002G023082F02LogDown = q11EdgeS002G023082F02LogY := by
  have hBridge1 : q11EdgeS002G023082F02LogDown = N3.frac (822847947021) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((822847947021 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-276663680755 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082F02LogDown - (1 : Rat)) = N3.frac (-276663680755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((822847947021 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922359574797 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082F02LogDown + (1 : Rat)) = N3.frac (1922359574797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-276663680755 : Int) * 1099511627776 * (1922359574797 : Int) = (-276663680755 : Int) * 1099511627776 * (1922359574797 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082F02LogDown - (1 : Rat)) / (q11EdgeS002G023082F02LogDown + (1 : Rat))) = N3.frac (-276663680755) (1922359574797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082F02LogDown = ((q11EdgeS002G023082F02LogDown - (1 : Rat)) / (q11EdgeS002G023082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082F02LogDown = N3.frac (-276663680755) (1922359574797) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt23 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-276663680755 : Int) * 1922359574797 = (-276663680755 : Int) * 1922359574797 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082F02LogDown = q11EdgeS002G023082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082F02LogH0 : Rat := ((6246179765062341949221735649959301649404103639929250734202087970574286664684865566219452760512155500388568393308066684909516 : Rat) / 6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441)
def q11EdgeS002G023082F02LogH1 : Rat := ((566555389246774842667180241302718001866147886820166241806502767015429294642148912196605490676992963 : Rat) / 1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849)
def q11EdgeS002G023082F02LogH2 : Rat := ((461033177749477859881853061805380015604896985285550653758328594495249274336 : Rat) / 2271016369275547814361678409051150534605990142111391782166712769171509404805)
def q11EdgeS002G023082F02LogH3 : Rat := ((124921827009158533905516447971011226117172703464829 : Rat) / 860357700199709520660982834838725652081105027145903)
def q11EdgeS002G023082F02LogH4 : Rat := ((3758092255744624548166684 : Rat) / 33259197013323323738320881)
def q11EdgeS002G023082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082F02LogP1 : Rat := ((76542792248904557370025 : Rat) / 3695466334813702637591209)
def q11EdgeS002G023082F02LogP2 : Rat := ((5858799045258963587205259899168066544768500625 : Rat) / 13656471431741420962872743410138502413985794081681)
def q11EdgeS002G023082F02LogP3 : Rat := ((448448838149337219071133468442366375206292597553033138847812568765625 : Rat) / 50467030428345506985815075756692234102355336491364261825926950426033542329)
def q11EdgeS002G023082F02LogP4 : Rat := ((34325526252727343259882963971943545382526055698446185107960652946808296174801773210625390625 : Rat) / 186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761)
def q11EdgeS002G023082F02LogP5 : Rat := ((2627371624796828386282095923201508838979014652072034884660406855146227617711451898048641180414331678729238291015625 : Rat) / 689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049)
def q11EdgeS002G023082F02LogP6 : Rat := ((201106360437490448747504091531677451578142334158796417607014384236731202043545180633459510509374849542417666555624912319467619336181640625 : Rat) / 2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241)
theorem q11EdgeS002G023082F02LogH6_exact : hsum (q11EdgeS002G023082F02LogY ^ 2) 6 0 = q11EdgeS002G023082F02LogH6 := by
  have hBridge1 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt2 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge6 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge8 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082F02LogH5_exact : hsum (q11EdgeS002G023082F02LogY ^ 2) 5 1 = q11EdgeS002G023082F02LogH5 := by
  have hBridge1 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt2 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge6 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge8 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76542792248904557370025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3695466334813702637591209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH6)) = q11EdgeS002G023082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 5 0 q11EdgeS002G023082F02LogH6 q11EdgeS002G023082F02LogH5 q11EdgeS002G023082F02LogH6_exact hBridge32
theorem q11EdgeS002G023082F02LogH4_exact : hsum (q11EdgeS002G023082F02LogY ^ 2) 4 2 = q11EdgeS002G023082F02LogH4 := by
  have hBridge1 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt2 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge6 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge8 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F02LogH4 = N3.frac (3758092255744624548166684) (33259197013323323738320881) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76542792248904557370025 : Int) * (1 : Int) * (3695466334813702637591209 : Int) = (6958435658991323397275 : Int) * 3695466334813702637591209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH5) = N3.frac (6958435658991323397275) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33259197013323323738320881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3695466334813702637591209 + (6958435658991323397275 : Int) * 9) * (33259197013323323738320881 : Int) = (3758092255744624548166684 : Int) * 9 * 3695466334813702637591209 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH5)) = N3.frac (3758092255744624548166684) (33259197013323323738320881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33259197013323323738320881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33259197013323323738320881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3758092255744624548166684 : Int) * 33259197013323323738320881 = (3758092255744624548166684 : Int) * 33259197013323323738320881 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH5)) = q11EdgeS002G023082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 4 1 q11EdgeS002G023082F02LogH5 q11EdgeS002G023082F02LogH4 q11EdgeS002G023082F02LogH5_exact hBridge32
theorem q11EdgeS002G023082F02LogH3_exact : hsum (q11EdgeS002G023082F02LogY ^ 2) 3 3 = q11EdgeS002G023082F02LogH3 := by
  have hBridge1 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt2 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge6 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge8 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F02LogH3 = N3.frac (124921827009158533905516447971011226117172703464829) (860357700199709520660982834838725652081105027145903) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F02LogH4 = N3.frac (3758092255744624548166684) (33259197013323323738320881) := rfl
  have hInt19 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33259197013323323738320881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122908242885672788665854690691246521725872146735129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76542792248904557370025 : Int) * (3758092255744624548166684 : Int) * (122908242885672788665854690691246521725872146735129 : Int) = (287654874783677891380251039966386341614365247100 : Int) * 3695466334813702637591209 * 33259197013323323738320881 := rfl
  have hBridge23 : ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH4) = N3.frac (287654874783677891380251039966386341614365247100) (122908242885672788665854690691246521725872146735129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122908242885672788665854690691246521725872146735129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (860357700199709520660982834838725652081105027145903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122908242885672788665854690691246521725872146735129 + (287654874783677891380251039966386341614365247100 : Int) * 7) * (860357700199709520660982834838725652081105027145903 : Int) = (124921827009158533905516447971011226117172703464829 : Int) * 7 * 122908242885672788665854690691246521725872146735129 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH4)) = N3.frac (124921827009158533905516447971011226117172703464829) (860357700199709520660982834838725652081105027145903) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (860357700199709520660982834838725652081105027145903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (860357700199709520660982834838725652081105027145903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124921827009158533905516447971011226117172703464829 : Int) * 860357700199709520660982834838725652081105027145903 = (124921827009158533905516447971011226117172703464829 : Int) * 860357700199709520660982834838725652081105027145903 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH4)) = q11EdgeS002G023082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 3 2 q11EdgeS002G023082F02LogH4 q11EdgeS002G023082F02LogH3 q11EdgeS002G023082F02LogH4_exact hBridge32
theorem q11EdgeS002G023082F02LogH2_exact : hsum (q11EdgeS002G023082F02LogY ^ 2) 2 4 = q11EdgeS002G023082F02LogH2 := by
  have hBridge1 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt2 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge6 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge8 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F02LogH2 = N3.frac (461033177749477859881853061805380015604896985285550653758328594495249274336) (2271016369275547814361678409051150534605990142111391782166712769171509404805) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F02LogH3 = N3.frac (124921827009158533905516447971011226117172703464829) (860357700199709520660982834838725652081105027145903) := rfl
  have hInt19 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (860357700199709520660982834838725652081105027145903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454203273855109562872335681810230106921198028422278356433342553834301880961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76542792248904557370025 : Int) * (124921827009158533905516447971011226117172703464829 : Int) * (454203273855109562872335681810230106921198028422278356433342553834301880961 : Int) = (1365980778873659401903475999029981736739791372654459464997208132189478675 : Int) * 3695466334813702637591209 * 860357700199709520660982834838725652081105027145903 := rfl
  have hBridge23 : ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH3) = N3.frac (1365980778873659401903475999029981736739791372654459464997208132189478675) (454203273855109562872335681810230106921198028422278356433342553834301880961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454203273855109562872335681810230106921198028422278356433342553834301880961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2271016369275547814361678409051150534605990142111391782166712769171509404805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 454203273855109562872335681810230106921198028422278356433342553834301880961 + (1365980778873659401903475999029981736739791372654459464997208132189478675 : Int) * 5) * (2271016369275547814361678409051150534605990142111391782166712769171509404805 : Int) = (461033177749477859881853061805380015604896985285550653758328594495249274336 : Int) * 5 * 454203273855109562872335681810230106921198028422278356433342553834301880961 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH3)) = N3.frac (461033177749477859881853061805380015604896985285550653758328594495249274336) (2271016369275547814361678409051150534605990142111391782166712769171509404805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2271016369275547814361678409051150534605990142111391782166712769171509404805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2271016369275547814361678409051150534605990142111391782166712769171509404805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (461033177749477859881853061805380015604896985285550653758328594495249274336 : Int) * 2271016369275547814361678409051150534605990142111391782166712769171509404805 = (461033177749477859881853061805380015604896985285550653758328594495249274336 : Int) * 2271016369275547814361678409051150534605990142111391782166712769171509404805 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH3)) = q11EdgeS002G023082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 2 3 q11EdgeS002G023082F02LogH3 q11EdgeS002G023082F02LogH2 q11EdgeS002G023082F02LogH3_exact hBridge32
theorem q11EdgeS002G023082F02LogH1_exact : hsum (q11EdgeS002G023082F02LogY ^ 2) 1 5 = q11EdgeS002G023082F02LogH1 := by
  have hBridge1 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt2 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge6 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge8 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F02LogH1 = N3.frac (566555389246774842667180241302718001866147886820166241806502767015429294642148912196605490676992963) (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F02LogH2 = N3.frac (461033177749477859881853061805380015604896985285550653758328594495249274336) (2271016369275547814361678409051150534605990142111391782166712769171509404805) := rfl
  have hInt19 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2271016369275547814361678409051150534605990142111391782166712769171509404805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76542792248904557370025 : Int) * (461033177749477859881853061805380015604896985285550653758328594495249274336 : Int) * (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 : Int) = (7057753348866114195634333755256720161189359264292935144685054966233050944769916704655632377635680 : Int) * 3695466334813702637591209 * 2271016369275547814361678409051150534605990142111391782166712769171509404805 := rfl
  have hBridge23 : ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH2) = N3.frac (7057753348866114195634333755256720161189359264292935144685054966233050944769916704655632377635680) (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 + (7057753348866114195634333755256720161189359264292935144685054966233050944769916704655632377635680 : Int) * 3) * (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 : Int) = (566555389246774842667180241302718001866147886820166241806502767015429294642148912196605490676992963 : Int) * 3 * 1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH2)) = N3.frac (566555389246774842667180241302718001866147886820166241806502767015429294642148912196605490676992963) (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (566555389246774842667180241302718001866147886820166241806502767015429294642148912196605490676992963 : Int) * 1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 = (566555389246774842667180241302718001866147886820166241806502767015429294642148912196605490676992963 : Int) * 1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH2)) = q11EdgeS002G023082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 1 4 q11EdgeS002G023082F02LogH2 q11EdgeS002G023082F02LogH1 q11EdgeS002G023082F02LogH2_exact hBridge32
theorem q11EdgeS002G023082F02LogH0_exact : hsum (q11EdgeS002G023082F02LogY ^ 2) 0 6 = q11EdgeS002G023082F02LogH0 := by
  have hBridge1 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt2 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge6 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge8 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F02LogH0 = N3.frac (6246179765062341949221735649959301649404103639929250734202087970574286664684865566219452760512155500388568393308066684909516) (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F02LogH1 = N3.frac (566555389246774842667180241302718001866147886820166241806502767015429294642148912196605490676992963) (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849) := rfl
  have hInt19 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76542792248904557370025 : Int) * (566555389246774842667180241302718001866147886820166241806502767015429294642148912196605490676992963 : Int) * (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 : Int) = (43365731456613141839177416235400810610025665480572467757997834446920929858201545731901810447236149348646206235386712134075 : Int) * 3695466334813702637591209 * 1678492907693726185414637722642383845114875582667619919985453136147588731092136986475849574898071849 := rfl
  have hBridge23 : ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH1) = N3.frac (43365731456613141839177416235400810610025665480572467757997834446920929858201545731901810447236149348646206235386712134075) (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 + (43365731456613141839177416235400810610025665480572467757997834446920929858201545731901810447236149348646206235386712134075 : Int) * 1) * (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 : Int) = (6246179765062341949221735649959301649404103639929250734202087970574286664684865566219452760512155500388568393308066684909516 : Int) * 1 * 6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH1)) = N3.frac (6246179765062341949221735649959301649404103639929250734202087970574286664684865566219452760512155500388568393308066684909516) (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6246179765062341949221735649959301649404103639929250734202087970574286664684865566219452760512155500388568393308066684909516 : Int) * 6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 = (6246179765062341949221735649959301649404103639929250734202087970574286664684865566219452760512155500388568393308066684909516 : Int) * 6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082F02LogY ^ 2) * q11EdgeS002G023082F02LogH1)) = q11EdgeS002G023082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 0 5 q11EdgeS002G023082F02LogH1 q11EdgeS002G023082F02LogH0 q11EdgeS002G023082F02LogH1_exact hBridge32
theorem q11EdgeS002G023082F02LogP0_exact : (q11EdgeS002G023082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082F02LogP0 := by
  have hBridge1 : q11EdgeS002G023082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082F02LogP1_exact : (q11EdgeS002G023082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082F02LogP1 := by
  have hBridge1 : q11EdgeS002G023082F02LogP1 = N3.frac (76542792248904557370025) (3695466334813702637591209) := rfl
  have hBridge2 : q11EdgeS002G023082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt4 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge8 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge10 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76542792248904557370025 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1 * 3695466334813702637591209 := rfl
  have hBridge15 : (q11EdgeS002G023082F02LogP0 * (q11EdgeS002G023082F02LogY ^ 2)) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76542792248904557370025 : Int) * 3695466334813702637591209 = (76542792248904557370025 : Int) * 3695466334813702637591209 := rfl
  have hBridge19 : (q11EdgeS002G023082F02LogP0 * (q11EdgeS002G023082F02LogY ^ 2)) = q11EdgeS002G023082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 0 q11EdgeS002G023082F02LogP0 q11EdgeS002G023082F02LogP1 q11EdgeS002G023082F02LogP0_exact hBridge19
theorem q11EdgeS002G023082F02LogP2_exact : (q11EdgeS002G023082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082F02LogP2 := by
  have hBridge1 : q11EdgeS002G023082F02LogP2 = N3.frac (5858799045258963587205259899168066544768500625) (13656471431741420962872743410138502413985794081681) := rfl
  have hBridge2 : q11EdgeS002G023082F02LogP1 = N3.frac (76542792248904557370025) (3695466334813702637591209) := rfl
  have hBridge3 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt4 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge8 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge10 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge9.trans hBridge8
  have hInt11 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13656471431741420962872743410138502413985794081681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76542792248904557370025 : Int) * (76542792248904557370025 : Int) * (13656471431741420962872743410138502413985794081681 : Int) = (5858799045258963587205259899168066544768500625 : Int) * 3695466334813702637591209 * 3695466334813702637591209 := rfl
  have hBridge15 : (q11EdgeS002G023082F02LogP1 * (q11EdgeS002G023082F02LogY ^ 2)) = N3.frac (5858799045258963587205259899168066544768500625) (13656471431741420962872743410138502413985794081681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13656471431741420962872743410138502413985794081681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13656471431741420962872743410138502413985794081681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5858799045258963587205259899168066544768500625 : Int) * 13656471431741420962872743410138502413985794081681 = (5858799045258963587205259899168066544768500625 : Int) * 13656471431741420962872743410138502413985794081681 := rfl
  have hBridge19 : (q11EdgeS002G023082F02LogP1 * (q11EdgeS002G023082F02LogY ^ 2)) = q11EdgeS002G023082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 1 q11EdgeS002G023082F02LogP1 q11EdgeS002G023082F02LogP2 q11EdgeS002G023082F02LogP1_exact hBridge19
theorem q11EdgeS002G023082F02LogP3_exact : (q11EdgeS002G023082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082F02LogP3 := by
  have hBridge1 : q11EdgeS002G023082F02LogP3 = N3.frac (448448838149337219071133468442366375206292597553033138847812568765625) (50467030428345506985815075756692234102355336491364261825926950426033542329) := rfl
  have hBridge2 : q11EdgeS002G023082F02LogP2 = N3.frac (5858799045258963587205259899168066544768500625) (13656471431741420962872743410138502413985794081681) := rfl
  have hBridge3 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt4 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge8 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge10 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge9.trans hBridge8
  have hInt11 : (13656471431741420962872743410138502413985794081681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50467030428345506985815075756692234102355336491364261825926950426033542329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5858799045258963587205259899168066544768500625 : Int) * (76542792248904557370025 : Int) * (50467030428345506985815075756692234102355336491364261825926950426033542329 : Int) = (448448838149337219071133468442366375206292597553033138847812568765625 : Int) * 13656471431741420962872743410138502413985794081681 * 3695466334813702637591209 := rfl
  have hBridge15 : (q11EdgeS002G023082F02LogP2 * (q11EdgeS002G023082F02LogY ^ 2)) = N3.frac (448448838149337219071133468442366375206292597553033138847812568765625) (50467030428345506985815075756692234102355336491364261825926950426033542329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50467030428345506985815075756692234102355336491364261825926950426033542329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50467030428345506985815075756692234102355336491364261825926950426033542329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (448448838149337219071133468442366375206292597553033138847812568765625 : Int) * 50467030428345506985815075756692234102355336491364261825926950426033542329 = (448448838149337219071133468442366375206292597553033138847812568765625 : Int) * 50467030428345506985815075756692234102355336491364261825926950426033542329 := rfl
  have hBridge19 : (q11EdgeS002G023082F02LogP2 * (q11EdgeS002G023082F02LogY ^ 2)) = q11EdgeS002G023082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 2 q11EdgeS002G023082F02LogP2 q11EdgeS002G023082F02LogP3 q11EdgeS002G023082F02LogP2_exact hBridge19
theorem q11EdgeS002G023082F02LogP4_exact : (q11EdgeS002G023082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082F02LogP4 := by
  have hBridge1 : q11EdgeS002G023082F02LogP4 = N3.frac (34325526252727343259882963971943545382526055698446185107960652946808296174801773210625390625) (186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761) := rfl
  have hBridge2 : q11EdgeS002G023082F02LogP3 = N3.frac (448448838149337219071133468442366375206292597553033138847812568765625) (50467030428345506985815075756692234102355336491364261825926950426033542329) := rfl
  have hBridge3 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt4 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge8 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge10 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge9.trans hBridge8
  have hInt11 : (50467030428345506985815075756692234102355336491364261825926950426033542329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (448448838149337219071133468442366375206292597553033138847812568765625 : Int) * (76542792248904557370025 : Int) * (186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761 : Int) = (34325526252727343259882963971943545382526055698446185107960652946808296174801773210625390625 : Int) * 50467030428345506985815075756692234102355336491364261825926950426033542329 * 3695466334813702637591209 := rfl
  have hBridge15 : (q11EdgeS002G023082F02LogP3 * (q11EdgeS002G023082F02LogY ^ 2)) = N3.frac (34325526252727343259882963971943545382526055698446185107960652946808296174801773210625390625) (186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34325526252727343259882963971943545382526055698446185107960652946808296174801773210625390625 : Int) * 186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761 = (34325526252727343259882963971943545382526055698446185107960652946808296174801773210625390625 : Int) * 186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761 := rfl
  have hBridge19 : (q11EdgeS002G023082F02LogP3 * (q11EdgeS002G023082F02LogY ^ 2)) = q11EdgeS002G023082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 3 q11EdgeS002G023082F02LogP3 q11EdgeS002G023082F02LogP4 q11EdgeS002G023082F02LogP3_exact hBridge19
theorem q11EdgeS002G023082F02LogP5_exact : (q11EdgeS002G023082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082F02LogP5 := by
  have hBridge1 : q11EdgeS002G023082F02LogP5 = N3.frac (2627371624796828386282095923201508838979014652072034884660406855146227617711451898048641180414331678729238291015625) (689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049) := rfl
  have hBridge2 : q11EdgeS002G023082F02LogP4 = N3.frac (34325526252727343259882963971943545382526055698446185107960652946808296174801773210625390625) (186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761) := rfl
  have hBridge3 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt4 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge8 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge10 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge9.trans hBridge8
  have hInt11 : (186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34325526252727343259882963971943545382526055698446185107960652946808296174801773210625390625 : Int) * (76542792248904557370025 : Int) * (689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049 : Int) = (2627371624796828386282095923201508838979014652072034884660406855146227617711451898048641180414331678729238291015625 : Int) * 186499211965969576157181969182487093901652842518624435553939237349732081232459665163983286099785761 * 3695466334813702637591209 := rfl
  have hBridge15 : (q11EdgeS002G023082F02LogP4 * (q11EdgeS002G023082F02LogY ^ 2)) = N3.frac (2627371624796828386282095923201508838979014652072034884660406855146227617711451898048641180414331678729238291015625) (689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2627371624796828386282095923201508838979014652072034884660406855146227617711451898048641180414331678729238291015625 : Int) * 689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049 = (2627371624796828386282095923201508838979014652072034884660406855146227617711451898048641180414331678729238291015625 : Int) * 689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049 := rfl
  have hBridge19 : (q11EdgeS002G023082F02LogP4 * (q11EdgeS002G023082F02LogY ^ 2)) = q11EdgeS002G023082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 4 q11EdgeS002G023082F02LogP4 q11EdgeS002G023082F02LogP5 q11EdgeS002G023082F02LogP4_exact hBridge19
theorem q11EdgeS002G023082F02LogP6_exact : (q11EdgeS002G023082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082F02LogP6 := by
  have hBridge1 : q11EdgeS002G023082F02LogP6 = N3.frac (201106360437490448747504091531677451578142334158796417607014384236731202043545180633459510509374849542417666555624912319467619336181640625) (2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241) := rfl
  have hBridge2 : q11EdgeS002G023082F02LogP5 = N3.frac (2627371624796828386282095923201508838979014652072034884660406855146227617711451898048641180414331678729238291015625) (689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049) := rfl
  have hBridge3 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hInt4 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge8 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge10 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge9.trans hBridge8
  have hInt11 : (689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2627371624796828386282095923201508838979014652072034884660406855146227617711451898048641180414331678729238291015625 : Int) * (76542792248904557370025 : Int) * (2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241 : Int) = (201106360437490448747504091531677451578142334158796417607014384236731202043545180633459510509374849542417666555624912319467619336181640625 : Int) * 689201559289525423042506470413766759866008663827630918493787792903040637202962668943061216673879927893324687452519996975049 * 3695466334813702637591209 := rfl
  have hBridge15 : (q11EdgeS002G023082F02LogP5 * (q11EdgeS002G023082F02LogY ^ 2)) = N3.frac (201106360437490448747504091531677451578142334158796417607014384236731202043545180633459510509374849542417666555624912319467619336181640625) (2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201106360437490448747504091531677451578142334158796417607014384236731202043545180633459510509374849542417666555624912319467619336181640625 : Int) * 2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241 = (201106360437490448747504091531677451578142334158796417607014384236731202043545180633459510509374849542417666555624912319467619336181640625 : Int) * 2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241 := rfl
  have hBridge19 : (q11EdgeS002G023082F02LogP5 * (q11EdgeS002G023082F02LogY ^ 2)) = q11EdgeS002G023082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02LogY ^ 2) 5 q11EdgeS002G023082F02LogP5 q11EdgeS002G023082F02LogP6 q11EdgeS002G023082F02LogP5_exact hBridge19
def q11EdgeS002G023082F02LogPositive : QI := ⟨((3491923526561 : Rat) / 1099511627776), ((1745961763307 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082F02LogPositive_exact : logPos q11EdgeS002G023082F02LogArgument q11EdgeS002G023082F02LogK = q11EdgeS002G023082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082F02LogArgument q11EdgeS002G023082F02LogK q11EdgeS002G023082F02LogDown q11EdgeS002G023082F02LogUp q11EdgeS002G023082F02LogY q11EdgeS002G023082F02LogH0 q11EdgeS002G023082F02LogP6 q11EdgeS002G023082F02LogPositive
    q11EdgeS002G023082F02LogDown_exact q11EdgeS002G023082F02LogUp_exact q11EdgeS002G023082F02LogY_exact q11EdgeS002G023082F02LogH0_exact q11EdgeS002G023082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F02LogDown = N3.frac (822847947021) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082F02LogUp = N3.frac (411423973511) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G023082F02LogY = N3.frac (-276663680755) (1922359574797) := rfl
  have hBridge7 : q11EdgeS002G023082F02LogH0 = N3.frac (6246179765062341949221735649959301649404103639929250734202087970574286664684865566219452760512155500388568393308066684909516) (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441) := rfl
  have hBridge8 : q11EdgeS002G023082F02LogP6 = N3.frac (201106360437490448747504091531677451578142334158796417607014384236731202043545180633459510509374849542417666555624912319467619336181640625) (2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (822847947021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822847947020 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922359574797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922359574796 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-276663680755 : Int) * 1 < (0 : Int) * 1922359574797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276663680754 rfl
  have hBridge16 : q11EdgeS002G023082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G023082F02LogY) = N3.frac (276663680755) (1922359574797) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-276663680755) (1922359574797))
  have hInt18 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-276663680755 : Int) * (6246179765062341949221735649959301649404103639929250734202087970574286664684865566219452760512155500388568393308066684909516 : Int) * (11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477 : Int) = (-1728091084459548675712126692567342660273481865424319695913635825945390279810227379692630990805138459656420164417666239680057510685564580 : Int) * 1922359574797 * 6202814033605728807382558233723900838794077974448678266444090136127365734826664020487550950064919351039922187072679972775441 := rfl
  have hBridge22 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogH0) = N3.frac (-1728091084459548675712126692567342660273481865424319695913635825945390279810227379692630990805138459656420164417666239680057510685564580) (11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1728091084459548675712126692567342660273481865424319695913635825945390279810227379692630990805138459656420164417666239680057510685564580 : Int) * (11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477 : Int) = (-3456182168919097351424253385134685320546963730848639391827271651890780559620454759385261981610276919312840328835332479360115021371129160 : Int) * 1 * 11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogH0)) = N3.frac (-3456182168919097351424253385134685320546963730848639391827271651890780559620454759385261981610276919312840328835332479360115021371129160) (11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4896098278670343466622312077263343225343065797840544523675167198042400318589668554312146021200350977047733305073561705897173362648195061025156490962008004494077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276663680755 : Int) * (201106360437490448747504091531677451578142334158796417607014384236731202043545180633459510509374849542417666555624912319467619336181640625 : Int) * (4896098278670343466622312077263343225343065797840544523675167198042400318589668554312146021200350977047733305073561705897173362648195061025156490962008004494077 : Int) = (55638825901877819645641161582576309433047141673659783555864688649163905626922787463194250686784250808429599130817451191478056007585222442567138671875 : Int) * 1922359574797 * 2546921160255551286316551360265471225109879069600103287026303684787347843912864307202494869131056002091251671008575903450276346478312289395834744241 := rfl
  have hBridge32 : ((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) = N3.frac (55638825901877819645641161582576309433047141673659783555864688649163905626922787463194250686784250808429599130817451191478056007585222442567138671875) (4896098278670343466622312077263343225343065797840544523675167198042400318589668554312146021200350977047733305073561705897173362648195061025156490962008004494077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1922359574797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-276663680755 : Int) * (-276663680755 : Int) * (3695466334813702637591209 : Int) = (76542792248904557370025 : Int) * 1922359574797 * 1922359574797 := rfl
  have hBridge37 : (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) = N3.frac (76542792248904557370025) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G023082F02LogY ^ 2) = (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogY) := pow_two q11EdgeS002G023082F02LogY
  have hBridge39 : (q11EdgeS002G023082F02LogY ^ 2) = N3.frac (76542792248904557370025) (3695466334813702637591209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3695466334813702637591209 - (76542792248904557370025 : Int) * 1) * (3695466334813702637591209 : Int) = (3618923542564798080221184 : Int) * 1 * 3695466334813702637591209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2)) = N3.frac (3618923542564798080221184) (3695466334813702637591209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4896098278670343466622312077263343225343065797840544523675167198042400318589668554312146021200350977047733305073561705897173362648195061025156490962008004494077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3695466334813702637591209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4794687252450461553361493134296845910707391542983698182101957957334570103785380003012803251005061819124971860287710184437017204505130075691565759309791207882752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3618923542564798080221184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (55638825901877819645641161582576309433047141673659783555864688649163905626922787463194250686784250808429599130817451191478056007585222442567138671875 : Int) * 3695466334813702637591209 * (4794687252450461553361493134296845910707391542983698182101957957334570103785380003012803251005061819124971860287710184437017204505130075691565759309791207882752 : Int) = (55638825901877819645641161582576309433047141673659783555864688649163905626922787463194250686784250808429599130817451191478056007585222442567138671875 : Int) * 4896098278670343466622312077263343225343065797840544523675167198042400318589668554312146021200350977047733305073561705897173362648195061025156490962008004494077 * (3618923542564798080221184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) / ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2))) = N3.frac (55638825901877819645641161582576309433047141673659783555864688649163905626922787463194250686784250808429599130817451191478056007585222442567138671875) (4794687252450461553361493134296845910707391542983698182101957957334570103785380003012803251005061819124971860287710184437017204505130075691565759309791207882752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4794687252450461553361493134296845910707391542983698182101957957334570103785380003012803251005061819124971860287710184437017204505130075691565759309791207882752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (55638825901877819645641161582576309433047141673659783555864688649163905626922787463194250686784250808429599130817451191478056007585222442567138671875 : Int) * (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 : Int) = (55638825901877819645641161582576309433047141673659783555864688649163905626922787463194250686784250808429599130817451191478056007585222442567138671875 : Int) * 1 * 4794687252450461553361493134296845910707391542983698182101957957334570103785380003012803251005061819124971860287710184437017204505130075691565759309791207882752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) / ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2)))) = N3.frac (55638825901877819645641161582576309433047141673659783555864688649163905626922787463194250686784250808429599130817451191478056007585222442567138671875) (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G023082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G023082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G023082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G023082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((411423973511 : Int) * 1099511627776 - (822847947021 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G023082F02LogUp - q11EdgeS002G023082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822847947021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (822847947021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (822847947021 : Int) = (1 : Int) * 1099511627776 * (822847947021 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G023082F02LogUp - q11EdgeS002G023082F02LogDown) / q11EdgeS002G023082F02LogDown) = N3.frac (1) (822847947021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (266371514025025641853416285238713661705966196832427676783442108740809450210298889056266847278058989951387325571539454690945400250285004205086986628321733771264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3456182168919097351424253385134685320546963730848639391827271651890780559620454759385261981610276919312840328835332479360115021371129160 : Int) * 2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 - (55638825901877819645641161582576309433047141673659783555864688649163905626922787463194250686784250808429599130817451191478056007585222442567138671875 : Int) * 11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477) * (266371514025025641853416285238713661705966196832427676783442108740809450210298889056266847278058989951387325571539454690945400250285004205086986628321733771264 : Int) = (-77207771725280777892549830957570071985867838291172106091549134614955402169874154923436104886118810727240360135170577546310612122912124791034439023785019309995 : Int) * 11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477 * 2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) / ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2))))) = N3.frac (-77207771725280777892549830957570071985867838291172106091549134614955402169874154923436104886118810727240360135170577546310612122912124791034439023785019309995) (266371514025025641853416285238713661705966196832427676783442108740809450210298889056266847278058989951387325571539454690945400250285004205086986628321733771264) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G023082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (266371514025025641853416285238713661705966196832427676783442108740809450210298889056266847278058989951387325571539454690945400250285004205086986628321733771264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (25403167154791416344968441509124151392552013095133559873909197687226243039159668832422909477048777575625164563325829953283824944523334904202173865158246400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-77207771725280777892549830957570071985867838291172106091549134614955402169874154923436104886118810727240360135170577546310612122912124791034439023785019309995 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 266371514025025641853416285238713661705966196832427676783442108740809450210298889056266847278058989951387325571539454690945400250285004205086986628321733771264) * (25403167154791416344968441509124151392552013095133559873909197687226243039159668832422909477048777575625164563325829953283824944523334904202173865158246400000000000000000000 : Int) = (80677561561047695799109098146794411772865839892625838116817942724100732697402839076442943903787707107084376880706985270534624871644398762815496708590742534284191812275084869 : Int) * 266371514025025641853416285238713661705966196832427676783442108740809450210298889056266847278058989951387325571539454690945400250285004205086986628321733771264 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) / ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2))))) + ((q11EdgeS002G023082F02LogK : Rat) * L2.lo)) = N3.frac (80677561561047695799109098146794411772865839892625838116817942724100732697402839076442943903787707107084376880706985270534624871644398762815496708590742534284191812275084869) (25403167154791416344968441509124151392552013095133559873909197687226243039159668832422909477048777575625164563325829953283824944523334904202173865158246400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3456182168919097351424253385134685320546963730848639391827271651890780559620454759385261981610276919312840328835332479360115021371129160 : Int) * 2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 + (55638825901877819645641161582576309433047141673659783555864688649163905626922787463194250686784250808429599130817451191478056007585222442567138671875 : Int) * 11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477) * (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 : Int) = (-694869945416249349229192839326848324707657925754454671476622644422869242230539583057079369048680795171594739599675999655160606723253011104139506328930896446205 : Int) * 11924038948187173298903228560695569362360375377202824182780116187259344642237093300922426940998671743211201995313003362599854296724160477 * 2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) / ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2))))) = N3.frac (-694869945416249349229192839326848324707657925754454671476622644422869242230539583057079369048680795171594739599675999655160606723253011104139506328930896446205) (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822847947021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-694869945416249349229192839326848324707657925754454671476622644422869242230539583057079369048680795171594739599675999655160606723253011104139506328930896446205 : Int) * 822847947021 + (1 : Int) * 2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376) * (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 : Int) = (-694869945413335878235062683362803593012041890402365789095175829485333041675397376643778682200364350138660987182024434281110797956623782802554704242145715421949 : Int) * 2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 * 822847947021 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) / ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2))))) + ((q11EdgeS002G023082F02LogUp - q11EdgeS002G023082F02LogDown) / q11EdgeS002G023082F02LogDown)) = N3.frac (-694869945413335878235062683362803593012041890402365789095175829485333041675397376643778682200364350138660987182024434281110797956623782802554704242145715421949) (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G023082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (228628504393122747104715973582117362532968117856202038865182779185036187352437019491806185293438998180626481069932469579554424500710014137819564786424217600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-694869945413335878235062683362803593012041890402365789095175829485333041675397376643778682200364350138660987182024434281110797956623782802554704242145715421949 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376) * (228628504393122747104715973582117362532968117856202038865182779185036187352437019491806185293438998180626481069932469579554424500710014137819564786424217600000000000000000000 : Int) = (726098054060319376290518614410403437563627602659838490975549608306381541567878156416731258225574234532419580807476245786356685032572779914710025299724050854100911963997728659 : Int) * 2397343626225230776680746567148422955353695771491849091050978978667285051892690001506401625502530909562485930143855092218508602252565037845782879654895603941376 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) / ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2))))) + ((q11EdgeS002G023082F02LogUp - q11EdgeS002G023082F02LogDown) / q11EdgeS002G023082F02LogDown)) + ((q11EdgeS002G023082F02LogK : Rat) * L2.hi)) = N3.frac (726098054060319376290518614410403437563627602659838490975549608306381541567878156416731258225574234532419580807476245786356685032572779914710025299724050854100911963997728659) (228628504393122747104715973582117362532968117856202038865182779185036187352437019491806185293438998180626481069932469579554424500710014137819564786424217600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (25403167154791416344968441509124151392552013095133559873909197687226243039159668832422909477048777575625164563325829953283824944523334904202173865158246400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3491923526561 : Int) * 25403167154791416344968441509124151392552013095133559873909197687226243039159668832422909477048777575625164563325829953283824944523334904202173865158246400000000000000000000 ≤ (80677561561047695799109098146794411772865839892625838116817942724100732697402839076442943903787707107084376880706985270534624871644398762815496708590742534284191812275084869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8192472358304391200405095747452972027799144535714564946364618346353629268478348378842090757946649260099007126121239552364147697989265474725791456748596099189982202737721344 rfl
  have hInt115 : (80677561561047695799109098146794411772865839892625838116817942724100732697402839076442943903787707107084376880706985270534624871644398762815496708590742534284191812275084869 : Int) * 1099511627776 < ((3491923526561 : Int)+1) * 25403167154791416344968441509124151392552013095133559873909197687226243039159668832422909477048777575625164563325829953283824944523334904202173865158246400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17210694796487025144563345761671179364752868559418994927544579340872613770681320453580818719102128315526157437204590400919677246534069429476382408409650300810017797262278655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) / ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2))))) + ((q11EdgeS002G023082F02LogK : Rat) * L2.lo))) = N3.frac (3491923526561) 1099511627776 := root129_rdn_cert (3491923526561 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (228628504393122747104715973582117362532968117856202038865182779185036187352437019491806185293438998180626481069932469579554424500710014137819564786424217600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3491923526614 : Int)-1) * 228628504393122747104715973582117362532968117856202038865182779185036187352437019491806185293438998180626481069932469579554424500710014137819564786424217600000000000000000000 < (726098054060319376290518614410403437563627602659838490975549608306381541567878156416731258225574234532419580807476245786356685032572779914710025299724050854100911963997728659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158857101930844731029771216669904389281525665436097294540765880072254312391649525789673225386930986028900823016472529016468534632235077046449370547793809701215746223855632383 rfl
  have hInt119 : (726098054060319376290518614410403437563627602659838490975549608306381541567878156416731258225574234532419580807476245786356685032572779914710025299724050854100911963997728659 : Int) * 1099511627776 ≤ (3491923526614 : Int) * 228628504393122747104715973582117362532968117856202038865182779185036187352437019491806185293438998180626481069932469579554424500710014137819564786424217600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69771402462278016074944756912212973251442452420104744324416899112781874960787493702132959906508012151725658053459940563085889868474937091370194238630407898784253776144367616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) / ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2))))) + ((q11EdgeS002G023082F02LogUp - q11EdgeS002G023082F02LogDown) / q11EdgeS002G023082F02LogDown)) + ((q11EdgeS002G023082F02LogK : Rat) * L2.hi))) = N3.frac (3491923526614) 1099511627776 := root129_rup_cert (3491923526614 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G023082F02LogPositive.lo = N3.frac (3491923526561) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G023082F02LogPositive.hi = N3.frac (1745961763307) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3491923526561 : Int) * 1099511627776 = (3491923526561 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) / ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2))))) + ((q11EdgeS002G023082F02LogK : Rat) * L2.lo))) = q11EdgeS002G023082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3491923526614 : Int) * 549755813888 = (1745961763307 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G023082F02LogY * q11EdgeS002G023082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082F02LogY) * q11EdgeS002G023082F02LogP6) / ((1 : Rat) - (q11EdgeS002G023082F02LogY ^ 2))))) + ((q11EdgeS002G023082F02LogUp - q11EdgeS002G023082F02LogDown) / q11EdgeS002G023082F02LogDown)) + ((q11EdgeS002G023082F02LogK : Rat) * L2.hi))) = q11EdgeS002G023082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G023082F02LogValue : QI := ⟨((3491923526561 : Rat) / 1099511627776), ((1745961763307 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082F02LogValue_exact : logI q11EdgeS002G023082F02LogArgument = q11EdgeS002G023082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082F02LogArgument q11EdgeS002G023082F02LogK q11EdgeS002G023082F02LogPositive q11EdgeS002G023082F02LogValue q11EdgeS002G023082F02LogK_exact q11EdgeS002G023082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F02LogArgument = N3.frac (606302182634592072776192942814249255250162681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (606302182634592072776192942814249255250162681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606302182634592072776192942814249255250162680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082F02LogPositive.lo = N3.frac (3491923526561) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G023082F02LogPositive.hi = N3.frac (1745961763307) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G023082F02LogValue.lo = N3.frac (3491923526561) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G023082F02LogValue.hi = N3.frac (1745961763307) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3491923526561 : Int) * 1099511627776 = (3491923526561 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G023082F02LogPositive.lo = q11EdgeS002G023082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1745961763307 : Int) * 549755813888 = (1745961763307 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G023082F02LogPositive.hi = q11EdgeS002G023082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082F02AtanMagnitude : Rat := ((24606351320409462870709 : Rat) / 910855274550000000000)
def q11EdgeS002G023082F02AtanReduced : Rat := ((910855274550000000000 : Rat) / 24606351320409462870709)
def q11EdgeS002G023082F02AtanRatio : Rat := ((910855274550000000000 : Rat) / 24606351320409462870709)
def q11EdgeS002G023082F02AtanDown : Rat := ((40700709851 : Rat) / 1099511627776)
def q11EdgeS002G023082F02AtanUp : Rat := ((10175177463 : Rat) / 274877906944)
def q11EdgeS002G023082F02AtanIndex : Nat := 0
theorem q11EdgeS002G023082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082F02AtanArgument = q11EdgeS002G023082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082F02AtanArgument = N3.frac (24606351320409462870709) (910855274550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (0 : Int) * 910855274550000000000 ≤ (24606351320409462870709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24606351320409462870709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082F02AtanMagnitude = N3.frac (24606351320409462870709) (910855274550000000000) := rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24606351320409462870709 : Int) * 910855274550000000000 = (24606351320409462870709 : Int) * 910855274550000000000 := rfl
  have hBridge11 : q11EdgeS002G023082F02AtanArgument = q11EdgeS002G023082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082F02AtanMagnitude = q11EdgeS002G023082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G023082F02AtanMagnitude = N3.frac (24606351320409462870709) (910855274550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (1 : Int) * 910855274550000000000 < (24606351320409462870709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23695496045859462870708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24606351320409462870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24606351320409462870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 910855274550000000000 * (24606351320409462870709 : Int) = (910855274550000000000 : Int) * 1 * (24606351320409462870709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082F02AtanMagnitude) = N3.frac (910855274550000000000) (24606351320409462870709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082F02AtanReduced = N3.frac (910855274550000000000) (24606351320409462870709) := rfl
  have hInt14 : (24606351320409462870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24606351320409462870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (910855274550000000000 : Int) * 24606351320409462870709 = (910855274550000000000 : Int) * 24606351320409462870709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082F02AtanMagnitude) = q11EdgeS002G023082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082F02AtanIndex_exact : atIdx q11EdgeS002G023082F02AtanReduced = q11EdgeS002G023082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G023082F02AtanReduced = N3.frac (910855274550000000000) (24606351320409462870709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24606351320409462870709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24606351320409462870708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (910855274550000000000 : Int) * 8 < (1 : Int) * 24606351320409462870709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17319509124009462870708 rfl
  have hBridge13 : q11EdgeS002G023082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082F02AtanIndex]
theorem q11EdgeS002G023082F02AtanRatio_exact : (q11EdgeS002G023082F02AtanReduced - (q11EdgeS002G023082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082F02AtanReduced * ((q11EdgeS002G023082F02AtanIndex : Rat) / 4)) = q11EdgeS002G023082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G023082F02AtanReduced = N3.frac (910855274550000000000) (24606351320409462870709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24606351320409462870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24606351320409462870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((910855274550000000000 : Int) * 1 - (0 : Int) * 24606351320409462870709) * (24606351320409462870709 : Int) = (910855274550000000000 : Int) * 24606351320409462870709 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082F02AtanReduced - ((q11EdgeS002G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (910855274550000000000) (24606351320409462870709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24606351320409462870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (910855274550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24606351320409462870709 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082F02AtanReduced * ((q11EdgeS002G023082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082F02AtanReduced * ((q11EdgeS002G023082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24606351320409462870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24606351320409462870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (910855274550000000000 : Int) * 1 * (24606351320409462870709 : Int) = (910855274550000000000 : Int) * 24606351320409462870709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082F02AtanReduced - ((q11EdgeS002G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082F02AtanReduced * ((q11EdgeS002G023082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (910855274550000000000) (24606351320409462870709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082F02AtanRatio = N3.frac (910855274550000000000) (24606351320409462870709) := rfl
  have hInt35 : (24606351320409462870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24606351320409462870709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (910855274550000000000 : Int) * 24606351320409462870709 = (910855274550000000000 : Int) * 24606351320409462870709 := rfl
  have hBridge38 : ((q11EdgeS002G023082F02AtanReduced - ((q11EdgeS002G023082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082F02AtanReduced * ((q11EdgeS002G023082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082F02AtanDown_exact : rdn q11EdgeS002G023082F02AtanRatio = q11EdgeS002G023082F02AtanDown := by
  have hBridge1 : q11EdgeS002G023082F02AtanRatio = N3.frac (910855274550000000000) (24606351320409462870709) := rfl
  have hInt2 : 0 < (24606351320409462870709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40700709851 : Int) * 24606351320409462870709 ≤ (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5069603085315464345641 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 < ((40700709851 : Int)+1) * 24606351320409462870709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19536748235093998525067 rfl
  have hBridge5 : (rdn q11EdgeS002G023082F02AtanRatio) = N3.frac (40700709851) 1099511627776 := root129_rdn_cert (40700709851 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40700709851 : Int) * 1099511627776 = (40700709851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082F02AtanRatio) = q11EdgeS002G023082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082F02AtanUp_exact : rup q11EdgeS002G023082F02AtanRatio = q11EdgeS002G023082F02AtanUp := by
  have hBridge1 : q11EdgeS002G023082F02AtanRatio = N3.frac (910855274550000000000) (24606351320409462870709) := rfl
  have hInt2 : 0 < (24606351320409462870709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40700709852 : Int)-1) * 24606351320409462870709 < (910855274550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5069603085315464345640 rfl
  have hInt4 : (910855274550000000000 : Int) * 1099511627776 ≤ (40700709852 : Int) * 24606351320409462870709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19536748235093998525068 rfl
  have hBridge5 : (rup q11EdgeS002G023082F02AtanRatio) = N3.frac (40700709852) 1099511627776 := root129_rup_cert (40700709852 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082F02AtanUp = N3.frac (10175177463) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40700709852 : Int) * 274877906944 = (10175177463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082F02AtanRatio) = q11EdgeS002G023082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082F02AtanH0 : Rat := ((8943412373193980554093806052292674571472189795807952506876158978890625242600746933092850702366461697962099461560550264965853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G023082F02AtanH1 : Rat := ((2465038691067836963617290980424610555694490836207149421348620397984997794592757383661940304662010587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G023082F02AtanH2 : Rat := ((1223227873275507042356284368263300591376956509696421106988728575653782610093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G023082F02AtanH3 : Rat := ((144534631436557881499272358567534115678250440921935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G023082F02AtanH4 : Rat := ((13283275085719543325788127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G023082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082F02AtanP1 : Rat := ((1656547782375288442201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G023082F02AtanP2 : Rat := ((2744150555292485997217444911213653317724401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G023082F02AtanP3 : Rat := ((4545816516873684027017342725194505252984204473719447753535846601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G023082F02AtanP4 : Rat := ((7530362270112059248273507876146028143167098713091781969786115936121265842500990808801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G023082F02AtanP5 : Rat := ((12474404919036674564739607498578013498289582777989930862949788068152707313252708341382071287815946330611001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G023082F02AtanP6 : Rat := ((20664447805081592816324977336308503435903190153026866288090896585288549728844079955780678042078865555159868821371406685803253201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G023082F02AtanH6_exact : hsum (-q11EdgeS002G023082F02AtanDown ^ 2) 6 0 = q11EdgeS002G023082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge8 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (-1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082F02AtanH5_exact : hsum (-q11EdgeS002G023082F02AtanDown ^ 2) 5 1 = q11EdgeS002G023082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge8 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (-1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1656547782375288442201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH6)) = q11EdgeS002G023082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F02AtanDown ^ 2) 5 0 q11EdgeS002G023082F02AtanH6 q11EdgeS002G023082F02AtanH5 q11EdgeS002G023082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_47e6c66077dce53e : q11EdgeS002G023082F02AtanH4 = N3.frac (13283275085719543325788127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanH4_exact : hsum (-q11EdgeS002G023082F02AtanDown ^ 2) 4 2 = q11EdgeS002G023082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge8 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (-1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F02AtanH4 = N3.frac (13283275085719543325788127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47e6c66077dce53e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1656547782375288442201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1656547782375288442201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH5) = N3.frac (-1656547782375288442201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1656547782375288442201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283275085719543325788127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH5)) = N3.frac (13283275085719543325788127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283275085719543325788127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283275085719543325788127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH5)) = q11EdgeS002G023082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F02AtanDown ^ 2) 4 1 q11EdgeS002G023082F02AtanH5 q11EdgeS002G023082F02AtanH4 q11EdgeS002G023082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a83ea1d6a10aba0c : q11EdgeS002G023082F02AtanH3 = N3.frac (144534631436557881499272358567534115678250440921935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanH3_exact : hsum (-q11EdgeS002G023082F02AtanDown ^ 2) 3 3 = q11EdgeS002G023082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge8 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (-1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F02AtanH3 = N3.frac (144534631436557881499272358567534115678250440921935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a83ea1d6a10aba0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F02AtanH4 = N3.frac (13283275085719543325788127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_47e6c66077dce53e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1656547782375288442201 : Int) * (13283275085719543325788127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-22004379885929628984634267339700466812411547527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH4) = N3.frac (-22004379885929628984634267339700466812411547527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-22004379885929628984634267339700466812411547527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144534631436557881499272358567534115678250440921935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH4)) = N3.frac (144534631436557881499272358567534115678250440921935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144534631436557881499272358567534115678250440921935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144534631436557881499272358567534115678250440921935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH4)) = q11EdgeS002G023082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F02AtanDown ^ 2) 3 2 q11EdgeS002G023082F02AtanH4 q11EdgeS002G023082F02AtanH3 q11EdgeS002G023082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d1e80c1ffcefa56c : q11EdgeS002G023082F02AtanH2 = N3.frac (1223227873275507042356284368263300591376956509696421106988728575653782610093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanH2_exact : hsum (-q11EdgeS002G023082F02AtanDown ^ 2) 2 4 = q11EdgeS002G023082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge8 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (-1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F02AtanH2 = N3.frac (1223227873275507042356284368263300591376956509696421106988728575653782610093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1e80c1ffcefa56c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F02AtanH3 = N3.frac (144534631436557881499272358567534115678250440921935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a83ea1d6a10aba0c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1656547782375288442201 : Int) * (144534631436557881499272358567534115678250440921935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-239428523182659608988159950308388018297966167676566197908904368400578935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH3) = N3.frac (-239428523182659608988159950308388018297966167676566197908904368400578935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-239428523182659608988159950308388018297966167676566197908904368400578935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223227873275507042356284368263300591376956509696421106988728575653782610093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH3)) = N3.frac (1223227873275507042356284368263300591376956509696421106988728575653782610093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223227873275507042356284368263300591376956509696421106988728575653782610093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223227873275507042356284368263300591376956509696421106988728575653782610093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH3)) = q11EdgeS002G023082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F02AtanDown ^ 2) 2 3 q11EdgeS002G023082F02AtanH3 q11EdgeS002G023082F02AtanH2 q11EdgeS002G023082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e9db661e153fb9c0 : q11EdgeS002G023082F02AtanH1 = N3.frac (2465038691067836963617290980424610555694490836207149421348620397984997794592757383661940304662010587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanH1_exact : hsum (-q11EdgeS002G023082F02AtanDown ^ 2) 1 5 = q11EdgeS002G023082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge8 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (-1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F02AtanH1 = N3.frac (2465038691067836963617290980424610555694490836207149421348620397984997794592757383661940304662010587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9db661e153fb9c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F02AtanH2 = N3.frac (1223227873275507042356284368263300591376956509696421106988728575653782610093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1e80c1ffcefa56c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1656547782375288442201 : Int) * (1223227873275507042356284368263300591376956509696421106988728575653782610093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2026335420814181548959090201222136671632887114784527940212659049665988683882451614580905749734693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH2) = N3.frac (-2026335420814181548959090201222136671632887114784527940212659049665988683882451614580905749734693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2026335420814181548959090201222136671632887114784527940212659049665988683882451614580905749734693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465038691067836963617290980424610555694490836207149421348620397984997794592757383661940304662010587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH2)) = N3.frac (2465038691067836963617290980424610555694490836207149421348620397984997794592757383661940304662010587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465038691067836963617290980424610555694490836207149421348620397984997794592757383661940304662010587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465038691067836963617290980424610555694490836207149421348620397984997794592757383661940304662010587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH2)) = q11EdgeS002G023082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F02AtanDown ^ 2) 1 4 q11EdgeS002G023082F02AtanH2 q11EdgeS002G023082F02AtanH1 q11EdgeS002G023082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_576d52ecc8984249 : q11EdgeS002G023082F02AtanH0 = N3.frac (8943412373193980554093806052292674571472189795807952506876158978890625242600746933092850702366461697962099461560550264965853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanH0_exact : hsum (-q11EdgeS002G023082F02AtanDown ^ 2) 0 6 = q11EdgeS002G023082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge8 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (-1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F02AtanH0 = N3.frac (8943412373193980554093806052292674571472189795807952506876158978890625242600746933092850702366461697962099461560550264965853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_576d52ecc8984249
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F02AtanH1 = N3.frac (2465038691067836963617290980424610555694490836207149421348620397984997794592757383661940304662010587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9db661e153fb9c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1656547782375288442201 : Int) * (2465038691067836963617290980424610555694490836207149421348620397984997794592757383661940304662010587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4083454377157709063953878697761573080240776345306965082075691522718767687607806298870446749215887963305029325019799581987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH1) = N3.frac (-4083454377157709063953878697761573080240776345306965082075691522718767687607806298870446749215887963305029325019799581987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4083454377157709063953878697761573080240776345306965082075691522718767687607806298870446749215887963305029325019799581987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943412373193980554093806052292674571472189795807952506876158978890625242600746933092850702366461697962099461560550264965853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH1)) = N3.frac (8943412373193980554093806052292674571472189795807952506876158978890625242600746933092850702366461697962099461560550264965853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943412373193980554093806052292674571472189795807952506876158978890625242600746933092850702366461697962099461560550264965853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943412373193980554093806052292674571472189795807952506876158978890625242600746933092850702366461697962099461560550264965853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082F02AtanDown ^ 2)) * q11EdgeS002G023082F02AtanH1)) = q11EdgeS002G023082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F02AtanDown ^ 2) 0 5 q11EdgeS002G023082F02AtanH1 q11EdgeS002G023082F02AtanH0 q11EdgeS002G023082F02AtanH1_exact hBridge33
theorem q11EdgeS002G023082F02AtanP0_exact : (q11EdgeS002G023082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G023082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a7d9fa6b2d5d7c52 : q11EdgeS002G023082F02AtanP1 = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanP1_exact : (q11EdgeS002G023082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G023082F02AtanP1 = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7d9fa6b2d5d7c52
  have hBridge2 : q11EdgeS002G023082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge10 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1656547782375288442201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F02AtanP0 * (q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1656547782375288442201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1656547782375288442201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F02AtanP0 * (q11EdgeS002G023082F02AtanDown ^ 2)) = q11EdgeS002G023082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02AtanDown ^ 2) 0 q11EdgeS002G023082F02AtanP0 q11EdgeS002G023082F02AtanP1 q11EdgeS002G023082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8a43016f0bc85a57 : q11EdgeS002G023082F02AtanP2 = N3.frac (2744150555292485997217444911213653317724401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanP2_exact : (q11EdgeS002G023082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G023082F02AtanP2 = N3.frac (2744150555292485997217444911213653317724401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a43016f0bc85a57
  have hBridge2 : q11EdgeS002G023082F02AtanP1 = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7d9fa6b2d5d7c52
  have hBridge3 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge10 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1656547782375288442201 : Int) * (1656547782375288442201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2744150555292485997217444911213653317724401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F02AtanP1 * (q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (2744150555292485997217444911213653317724401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2744150555292485997217444911213653317724401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2744150555292485997217444911213653317724401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F02AtanP1 * (q11EdgeS002G023082F02AtanDown ^ 2)) = q11EdgeS002G023082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02AtanDown ^ 2) 1 q11EdgeS002G023082F02AtanP1 q11EdgeS002G023082F02AtanP2 q11EdgeS002G023082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_786b462a25961b09 : q11EdgeS002G023082F02AtanP3 = N3.frac (4545816516873684027017342725194505252984204473719447753535846601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanP3_exact : (q11EdgeS002G023082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G023082F02AtanP3 = N3.frac (4545816516873684027017342725194505252984204473719447753535846601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_786b462a25961b09
  have hBridge2 : q11EdgeS002G023082F02AtanP2 = N3.frac (2744150555292485997217444911213653317724401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a43016f0bc85a57
  have hBridge3 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge10 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2744150555292485997217444911213653317724401 : Int) * (1656547782375288442201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4545816516873684027017342725194505252984204473719447753535846601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F02AtanP2 * (q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (4545816516873684027017342725194505252984204473719447753535846601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4545816516873684027017342725194505252984204473719447753535846601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4545816516873684027017342725194505252984204473719447753535846601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F02AtanP2 * (q11EdgeS002G023082F02AtanDown ^ 2)) = q11EdgeS002G023082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02AtanDown ^ 2) 2 q11EdgeS002G023082F02AtanP2 q11EdgeS002G023082F02AtanP3 q11EdgeS002G023082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c4af6ddf2265eb89 : q11EdgeS002G023082F02AtanP4 = N3.frac (7530362270112059248273507876146028143167098713091781969786115936121265842500990808801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanP4_exact : (q11EdgeS002G023082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G023082F02AtanP4 = N3.frac (7530362270112059248273507876146028143167098713091781969786115936121265842500990808801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4af6ddf2265eb89
  have hBridge2 : q11EdgeS002G023082F02AtanP3 = N3.frac (4545816516873684027017342725194505252984204473719447753535846601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_786b462a25961b09
  have hBridge3 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge10 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4545816516873684027017342725194505252984204473719447753535846601 : Int) * (1656547782375288442201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7530362270112059248273507876146028143167098713091781969786115936121265842500990808801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F02AtanP3 * (q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (7530362270112059248273507876146028143167098713091781969786115936121265842500990808801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7530362270112059248273507876146028143167098713091781969786115936121265842500990808801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7530362270112059248273507876146028143167098713091781969786115936121265842500990808801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F02AtanP3 * (q11EdgeS002G023082F02AtanDown ^ 2)) = q11EdgeS002G023082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02AtanDown ^ 2) 3 q11EdgeS002G023082F02AtanP3 q11EdgeS002G023082F02AtanP4 q11EdgeS002G023082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e14e2c175f412106 : q11EdgeS002G023082F02AtanP5 = N3.frac (12474404919036674564739607498578013498289582777989930862949788068152707313252708341382071287815946330611001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanP5_exact : (q11EdgeS002G023082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G023082F02AtanP5 = N3.frac (12474404919036674564739607498578013498289582777989930862949788068152707313252708341382071287815946330611001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e14e2c175f412106
  have hBridge2 : q11EdgeS002G023082F02AtanP4 = N3.frac (7530362270112059248273507876146028143167098713091781969786115936121265842500990808801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4af6ddf2265eb89
  have hBridge3 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge10 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7530362270112059248273507876146028143167098713091781969786115936121265842500990808801 : Int) * (1656547782375288442201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12474404919036674564739607498578013498289582777989930862949788068152707313252708341382071287815946330611001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F02AtanP4 * (q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (12474404919036674564739607498578013498289582777989930862949788068152707313252708341382071287815946330611001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12474404919036674564739607498578013498289582777989930862949788068152707313252708341382071287815946330611001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12474404919036674564739607498578013498289582777989930862949788068152707313252708341382071287815946330611001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F02AtanP4 * (q11EdgeS002G023082F02AtanDown ^ 2)) = q11EdgeS002G023082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02AtanDown ^ 2) 4 q11EdgeS002G023082F02AtanP4 q11EdgeS002G023082F02AtanP5 q11EdgeS002G023082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef64b6acdf4838c0 : q11EdgeS002G023082F02AtanP6 = N3.frac (20664447805081592816324977336308503435903190153026866288090896585288549728844079955780678042078865555159868821371406685803253201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanP6_exact : (q11EdgeS002G023082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G023082F02AtanP6 = N3.frac (20664447805081592816324977336308503435903190153026866288090896585288549728844079955780678042078865555159868821371406685803253201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef64b6acdf4838c0
  have hBridge2 : q11EdgeS002G023082F02AtanP5 = N3.frac (12474404919036674564739607498578013498289582777989930862949788068152707313252708341382071287815946330611001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e14e2c175f412106
  have hBridge3 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40700709851 : Int) * (40700709851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1656547782375288442201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F02AtanDown ^ 2) = (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanDown) := pow_two q11EdgeS002G023082F02AtanDown
  have hBridge10 : (q11EdgeS002G023082F02AtanDown ^ 2) = N3.frac (1656547782375288442201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12474404919036674564739607498578013498289582777989930862949788068152707313252708341382071287815946330611001 : Int) * (1656547782375288442201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20664447805081592816324977336308503435903190153026866288090896585288549728844079955780678042078865555159868821371406685803253201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F02AtanP5 * (q11EdgeS002G023082F02AtanDown ^ 2)) = N3.frac (20664447805081592816324977336308503435903190153026866288090896585288549728844079955780678042078865555159868821371406685803253201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20664447805081592816324977336308503435903190153026866288090896585288549728844079955780678042078865555159868821371406685803253201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20664447805081592816324977336308503435903190153026866288090896585288549728844079955780678042078865555159868821371406685803253201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F02AtanP5 * (q11EdgeS002G023082F02AtanDown ^ 2)) = q11EdgeS002G023082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F02AtanDown ^ 2) 5 q11EdgeS002G023082F02AtanP5 q11EdgeS002G023082F02AtanP6 q11EdgeS002G023082F02AtanP5_exact hBridge19
def q11EdgeS002G023082F02AtanSeries : QI := ⟨((5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349 : Rat) / (45045 * 2 ^ 520)), ((5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G023082F02AtanShifted : QI := ⟨((5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349 : Rat) / (45045 * 2 ^ 520)), ((5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G023082F02AtanPositive : QI := ⟨((4523161135646682122561320276557428288122010508773650322289198151253382775969100688649373564048422252070551678418258548784891242017676464000776827647556573718190945280657718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4523161135649364220378752216986737315642185346498249296330057619250650923454134302418796869022953852339947841472743569968209524143963185500725616585456175732211740964727030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G023082F02AtanValue : QI := ⟨((1686426691299 : Rat) / 1099511627776), ((1686426691301 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d698dcf9f03040b6 : q11EdgeS002G023082F02AtanSeries.lo = N3.frac (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6258d3b500ff522b : q11EdgeS002G023082F02AtanSeries.hi = N3.frac (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanSeries_exact : atser q11EdgeS002G023082F02AtanRatio = q11EdgeS002G023082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082F02AtanRatio q11EdgeS002G023082F02AtanDown q11EdgeS002G023082F02AtanUp q11EdgeS002G023082F02AtanH0 q11EdgeS002G023082F02AtanP6 q11EdgeS002G023082F02AtanSeries
    q11EdgeS002G023082F02AtanDown_exact q11EdgeS002G023082F02AtanUp_exact q11EdgeS002G023082F02AtanH0_exact q11EdgeS002G023082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F02AtanDown = N3.frac (40700709851) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082F02AtanUp = N3.frac (10175177463) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G023082F02AtanH0 = N3.frac (8943412373193980554093806052292674571472189795807952506876158978890625242600746933092850702366461697962099461560550264965853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_576d52ecc8984249
  have hBridge7 : q11EdgeS002G023082F02AtanP6 = N3.frac (20664447805081592816324977336308503435903190153026866288090896585288549728844079955780678042078865555159868821371406685803253201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef64b6acdf4838c0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (40700709851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40700709851 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (40700709851 : Int) * (8943412373193980554093806052292674571472189795807952506876158978890625242600746933092850702366461697962099461560550264965853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (364003232079211532671908210370631881066255358794782411100754628989175771863069485559690226479478916642260208179779284002276353375717903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanH0) = N3.frac (364003232079211532671908210370631881066255358794782411100754628989175771863069485559690226479478916642260208179779284002276353375717903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40700709851 : Int) * (20664447805081592816324977336308503435903190153026866288090896585288549728844079955780678042078865555159868821371406685803253201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (841057694345759712598168838689243245768732318543626774199360958632275937626267623899274287182698675819799856817858971426599729405787983051 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanP6) = N3.frac (841057694345759712598168838689243245768732318543626774199360958632275937626267623899274287182698675819799856817858971426599729405787983051) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (841057694345759712598168838689243245768732318543626774199360958632275937626267623899274287182698675819799856817858971426599729405787983051 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (841057694345759712598168838689243245768732318543626774199360958632275937626267623899274287182698675819799856817858971426599729405787983051 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanP6) / (13 : Rat)) = N3.frac (841057694345759712598168838689243245768732318543626774199360958632275937626267623899274287182698675819799856817858971426599729405787983051) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((364003232079211532671908210370631881066255358794782411100754628989175771863069485559690226479478916642260208179779284002276353375717903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (841057694345759712598168838689243245768732318543626774199360958632275937626267623899274287182698675819799856817858971426599729405787983051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanH0) - ((q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanP6) / (13 : Rat))) = N3.frac (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((364003232079211532671908210370631881066255358794782411100754628989175771863069485559690226479478916642260208179779284002276353375717903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (841057694345759712598168838689243245768732318543626774199360958632275937626267623899274287182698675819799856817858971426599729405787983051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5720687773888553457641423133689200244225071684380434603065136751806856440688666145821802845013331036955901561679159856597335387474359166867590765882645503567779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanH0) + ((q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanP6) / (13 : Rat))) = N3.frac (5720687773888553457641423133689200244225071684380434603065136751806856440688666145821802845013331036955901561679159856597335387474359166867590765882645503567779) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10175177463 : Int) * 1099511627776 - (40700709851 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G023082F02AtanUp - q11EdgeS002G023082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5720687773888553457641423133689200244225071684380434603065136751806856440688666145821802845013331036955901561679159856597335387474359166867590765882645503567779 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanH0) + ((q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G023082F02AtanUp - q11EdgeS002G023082F02AtanDown)) = N3.frac (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082F02AtanSeries.lo = N3.frac (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d698dcf9f03040b6
  have hBridge52 : q11EdgeS002G023082F02AtanSeries.hi = N3.frac (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6258d3b500ff522b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanH0) - ((q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanP6) / (13 : Rat))) = q11EdgeS002G023082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanH0) + ((q11EdgeS002G023082F02AtanDown * q11EdgeS002G023082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G023082F02AtanUp - q11EdgeS002G023082F02AtanDown)) = q11EdgeS002G023082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f0283ff1408853bb : q11EdgeS002G023082F02AtanShifted.lo = N3.frac (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58125b7b6b304cc6 : q11EdgeS002G023082F02AtanShifted.hi = N3.frac (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanShifted_exact : atanS q11EdgeS002G023082F02AtanReduced = q11EdgeS002G023082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082F02AtanReduced q11EdgeS002G023082F02AtanRatio q11EdgeS002G023082F02AtanIndex q11EdgeS002G023082F02AtanSeries q11EdgeS002G023082F02AtanShifted
    q11EdgeS002G023082F02AtanIndex_exact q11EdgeS002G023082F02AtanRatio_exact q11EdgeS002G023082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F02AtanSeries.lo = N3.frac (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d698dcf9f03040b6
  have hBridge5 : q11EdgeS002G023082F02AtanSeries.hi = N3.frac (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6258d3b500ff522b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082F02AtanSeries.lo) = N3.frac (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082F02AtanSeries.hi) = N3.frac (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082F02AtanShifted.lo = N3.frac (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0283ff1408853bb
  have hBridge17 : q11EdgeS002G023082F02AtanShifted.hi = N3.frac (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58125b7b6b304cc6
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082F02AtanSeries.lo) = q11EdgeS002G023082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082F02AtanSeries.hi) = q11EdgeS002G023082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_75e1a98dc51ed743 : q11EdgeS002G023082F02AtanPositive.lo = N3.frac (4523161135646682122561320276557428288122010508773650322289198151253382775969100688649373564048422252070551678418258548784891242017676464000776827647556573718190945280657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0108ed9a59e60693 : q11EdgeS002G023082F02AtanPositive.hi = N3.frac (4523161135649364220378752216986737315642185346498249296330057619250650923454134302418796869022953852339947841472743569968209524143963185500725616585456175732211740964727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F02AtanPositive_exact : atanP q11EdgeS002G023082F02AtanMagnitude = q11EdgeS002G023082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082F02AtanMagnitude q11EdgeS002G023082F02AtanReduced q11EdgeS002G023082F02AtanShifted q11EdgeS002G023082F02AtanPositive
    q11EdgeS002G023082F02AtanReduced_exact q11EdgeS002G023082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F02AtanMagnitude = N3.frac (24606351320409462870709) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (1 : Int) * 910855274550000000000 < (24606351320409462870709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23695496045859462870708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082F02AtanShifted.lo = N3.frac (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0283ff1408853bb
  have hBridge24 : q11EdgeS002G023082F02AtanShifted.hi = N3.frac (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58125b7b6b304cc6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5720687774029172621090407003751784291441104860622880206401480377297307165934991015796939187371650225368396557520054260709699148802684620932064306694267344545699 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4523161135646682122561320276557428288122010508773650322289198151253382775969100688649373564048422252070551678418258548784891242017676464000776827647556573718190945280657718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082F02AtanShifted.hi) = N3.frac (4523161135646682122561320276557428288122010508773650322289198151253382775969100688649373564048422252070551678418258548784891242017676464000776827647556573718190945280657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5720687773888553451812893311873085435919761632263978909887821784299522895487094702500130597263296403333930751503058033166122379726596494881254641100534781024349 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4523161135649364220378752216986737315642185346498249296330057619250650923454134302418796869022953852339947841472743569968209524143963185500725616585456175732211740964727030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082F02AtanShifted.lo) = N3.frac (4523161135649364220378752216986737315642185346498249296330057619250650923454134302418796869022953852339947841472743569968209524143963185500725616585456175732211740964727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082F02AtanPositive.lo = N3.frac (4523161135646682122561320276557428288122010508773650322289198151253382775969100688649373564048422252070551678418258548784891242017676464000776827647556573718190945280657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75e1a98dc51ed743
  have hBridge46 : q11EdgeS002G023082F02AtanPositive.hi = N3.frac (4523161135649364220378752216986737315642185346498249296330057619250650923454134302418796869022953852339947841472743569968209524143963185500725616585456175732211740964727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0108ed9a59e60693
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4523161135646682122561320276557428288122010508773650322289198151253382775969100688649373564048422252070551678418258548784891242017676464000776827647556573718190945280657718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4523161135646682122561320276557428288122010508773650322289198151253382775969100688649373564048422252070551678418258548784891242017676464000776827647556573718190945280657718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082F02AtanShifted.hi) = q11EdgeS002G023082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4523161135649364220378752216986737315642185346498249296330057619250650923454134302418796869022953852339947841472743569968209524143963185500725616585456175732211740964727030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4523161135649364220378752216986737315642185346498249296330057619250650923454134302418796869022953852339947841472743569968209524143963185500725616585456175732211740964727030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082F02AtanShifted.lo) = q11EdgeS002G023082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082F02AtanValue_exact : atanI q11EdgeS002G023082F02AtanArgument = q11EdgeS002G023082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082F02AtanArgument q11EdgeS002G023082F02AtanMagnitude q11EdgeS002G023082F02AtanPositive q11EdgeS002G023082F02AtanValue
    q11EdgeS002G023082F02AtanMagnitude_exact q11EdgeS002G023082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F02AtanArgument = N3.frac (24606351320409462870709) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (0 : Int) * 910855274550000000000 ≤ (24606351320409462870709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24606351320409462870709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082F02AtanPositive.lo = N3.frac (4523161135646682122561320276557428288122010508773650322289198151253382775969100688649373564048422252070551678418258548784891242017676464000776827647556573718190945280657718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75e1a98dc51ed743
  have hBridge10 : q11EdgeS002G023082F02AtanPositive.hi = N3.frac (4523161135649364220378752216986737315642185346498249296330057619250650923454134302418796869022953852339947841472743569968209524143963185500725616585456175732211740964727030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0108ed9a59e60693
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1686426691299 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4523161135646682122561320276557428288122010508773650322289198151253382775969100688649373564048422252070551678418258548784891242017676464000776827647556573718190945280657718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1879519927031692492828826569119991781490577791833328007591287123412851261411585967626740700329513811126135400848555891583739599875500984950146508536349865920112748749737951232 rfl
  have hInt13 : (4523161135646682122561320276557428288122010508773650322289198151253382775969100688649373564048422252070551678418258548784891242017676464000776827647556573718190945280657718057 : Int) * 1099511627776 < ((1686426691299 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1069477671621941717866056028751992294741395027446869061254210070104955675769385338867597325846893244051098412881962976388464226546687165651597161968918972479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G023082F02AtanPositive.lo) = N3.frac (1686426691299) 1099511627776 := root129_rdn_cert (1686426691299 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1686426691301 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4523161135649364220378752216986737315642185346498249296330057619250650923454134302418796869022953852339947841472743569968209524143963185500725616585456175732211740964727030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1879520065477107971657777078887024211949074917038092930483469492320393597924919850469320709507042112594439405798163101385055328356382060098256426929654064825878453218101428223 rfl
  have hInt17 : (4523161135649364220378752216986737315642185346498249296330057619250650923454134302418796869022953852339947841472743569968209524143963185500725616585456175732211740964727030999 : Int) * 1099511627776 ≤ (1686426691301 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1069477533176526239037105518984959864282897902242104138362027701197413339256051456025017316669364942582794407932355766587148498065806090503487243575614773574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G023082F02AtanPositive.hi) = N3.frac (1686426691301) 1099511627776 := root129_rup_cert (1686426691301 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082F02AtanValue.lo = N3.frac (1686426691299) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G023082F02AtanValue.hi = N3.frac (1686426691301) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686426691299 : Int) * 1099511627776 = (1686426691299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082F02AtanPositive.lo) = q11EdgeS002G023082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686426691301 : Int) * 1099511627776 = (1686426691301 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082F02AtanPositive.hi) = q11EdgeS002G023082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082F02 : EV := ⟨⟨((3466636009293 : Rat) / 1099511627776), ((216664750589 : Rat) / 68719476736)⟩, ⟨((3491923526561 : Rat) / 2199023255552), ((1745961763307 : Rat) / 1099511627776)⟩, ⟨((1686426691299 : Rat) / 1099511627776), ((1686426691301 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G023082F02AtU_exact : edge q11EdgeS002G023082F02U q11EdgeS002G023082Y = q11EdgeS002G023082F02 := by
  refine q11Edge082_exact q11EdgeS002G023082F02U q11EdgeS002G023082Y q11EdgeS002G023082F02LogArgument q11EdgeS002G023082F02AtanArgument q11EdgeS002G023082F02LogValue q11EdgeS002G023082F02AtanValue q11EdgeS002G023082F02
    q11EdgeS002G023082F02LogArgument_exact q11EdgeS002G023082F02AtanArgument_exact q11EdgeS002G023082F02LogValue_exact q11EdgeS002G023082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F02U = N3.frac (24606351320409462870709) (5031641552646805205000) := rfl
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
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (24606351320409462870709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24606351320409462870709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082F02LogValue.lo = N3.frac (3491923526561) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G023082F02LogValue.hi = N3.frac (1745961763307) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3491923526561 : Int) * (2199023255552 : Int) = (3491923526561 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.lo) = N3.frac (3491923526561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1745961763307 : Int) * (1099511627776 : Int) = (1745961763307 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.hi) = N3.frac (1745961763307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082F02AtanValue.lo = N3.frac (1686426691299) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G023082F02AtanValue.hi = N3.frac (1686426691301) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3491923526561 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1292900271009 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.lo) - (1 : Rat)) = N3.frac (1292900271009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24606351320409462870709 : Int) * (1292900271009 : Int) * (11064696787872097584311078748160000 : Int) = (31813558290700059538387789227975381 : Int) * 5031641552646805205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.lo) - (1 : Rat))) = N3.frac (31813558290700059538387789227975381) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (1686426691299 : Int) * (8644294365525076237743030272 : Int) = (2400141635799373033031953125 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082F02AtanValue.lo) = N3.frac (2400141635799373033031953125) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31813558290700059538387789227975381 : Int) * 8644294365525076237743030272 + (2400141635799373033031953125 : Int) * 11064696787872097584311078748160000) * (11064696787872097584311078748160000 : Int) = (34885739584523257020668689227975381 : Int) * 11064696787872097584311078748160000 * 8644294365525076237743030272 := rfl
  have hBridge57 : ((q11EdgeS002G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F02AtanValue.lo)) = N3.frac (34885739584523257020668689227975381) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1745961763307 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (646450135531 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.hi) - (1 : Rat)) = N3.frac (646450135531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24606351320409462870709 : Int) * (646450135531 : Int) * (5532348393936048792155539374080000 : Int) = (15906779146002098079184745380061479 : Int) * 5031641552646805205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.hi) - (1 : Rat))) = N3.frac (15906779146002098079184745380061479) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (1686426691301 : Int) * (8644294365525076237743030272 : Int) = (2400141635802219455764921875 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082F02AtanValue.hi) = N3.frac (2400141635802219455764921875) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15906779146002098079184745380061479 : Int) * 8644294365525076237743030272 + (2400141635802219455764921875 : Int) * 5532348393936048792155539374080000) * (5532348393936048792155539374080000 : Int) = (17442869792915518530874295380061479 : Int) * 5532348393936048792155539374080000 * 8644294365525076237743030272 := rfl
  have hBridge77 : ((q11EdgeS002G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F02AtanValue.hi)) = N3.frac (17442869792915518530874295380061479) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11064696787872097584311078748160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3466636009293 : Int) * 11064696787872097584311078748160000 ≤ (34885739584523257020668689227975381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2800132743426930838243353512902656 rfl
  have hInt80 : (34885739584523257020668689227975381 : Int) * 1099511627776 < ((3466636009293 : Int)+1) * 11064696787872097584311078748160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8264564044445166746067725235257343 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F02AtanValue.lo))) = N3.frac (3466636009293) 1099511627776 := root129_rdn_cert (3466636009293 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5532348393936048792155539374080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3466636009424 : Int)-1) * 5532348393936048792155539374080000 < (17442869792915518530874295380061479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154456030390463683590948288200703 rfl
  have hInt84 : (17442869792915518530874295380061479 : Int) * 1099511627776 ≤ (3466636009424 : Int) * 5532348393936048792155539374080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4377892363545585108564591085879296 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F02AtanValue.hi))) = N3.frac (3466636009424) 1099511627776 := root129_rup_cert (3466636009424 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082F02.g.lo = N3.frac (3466636009293) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3466636009293 : Int) * 1099511627776 = (3466636009293 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F02AtanValue.lo))) = q11EdgeS002G023082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082F02.g.hi = N3.frac (216664750589) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3466636009424 : Int) * 68719476736 = (216664750589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F02AtanValue.hi))) = q11EdgeS002G023082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082F02.l.lo = N3.frac (3491923526561) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3491923526561 : Int) * 2199023255552 = (3491923526561 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.lo) = q11EdgeS002G023082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082F02.l.hi = N3.frac (1745961763307) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1745961763307 : Int) * 1099511627776 = (1745961763307 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F02LogValue.hi) = q11EdgeS002G023082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082F02.a.lo = N3.frac (1686426691299) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686426691299 : Int) * 1099511627776 = (1686426691299 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G023082F02AtanValue.lo = q11EdgeS002G023082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082F02.a.hi = N3.frac (1686426691301) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686426691301 : Int) * 1099511627776 = (1686426691301 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G023082F02AtanValue.hi = q11EdgeS002G023082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082F02_exact : edge (q11EdgeS002G023082X + frequencyEdge 2) q11EdgeS002G023082Y = q11EdgeS002G023082F02 := by
  rw [q11EdgeS002G023082F02U_exact]
  exact q11EdgeS002G023082F02AtU_exact

end Li2Lean.P0.Q11Data
end
