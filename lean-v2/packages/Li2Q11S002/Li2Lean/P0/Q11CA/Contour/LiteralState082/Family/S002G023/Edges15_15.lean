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
def q11EdgeS002G023082E2U : Rat := ((1963964333498839448209 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082E2LogArgument : Rat := ((4686813234431096535303094254283459593307681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082E2AtanArgument : Rat := ((1963964333498839448209 : Rat) / 910855274550000000000)
theorem q11EdgeS002G023082E2U_exact : q11EdgeS002G023082X - 2 = q11EdgeS002G023082E2U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 1 - (2 : Int) * 5031641552646805205000) * (5031641552646805205000 : Int) = (1963964333498839448209 : Int) * 5031641552646805205000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082X - (2 : Rat)) = N3.frac (1963964333498839448209) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082E2U = N3.frac (1963964333498839448209) (5031641552646805205000) := rfl
  have hInt9 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1963964333498839448209 : Int) * 5031641552646805205000 = (1963964333498839448209 : Int) * 5031641552646805205000 := rfl
  have hBridge12 : (q11EdgeS002G023082X - (2 : Rat)) = q11EdgeS002G023082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082E2LogArgument_exact : q11EdgeS002G023082E2U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082E2LogArgument := by
  have hBridge1 : q11EdgeS002G023082E2U = N3.frac (1963964333498839448209) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963964333498839448209 : Int) * (1963964333498839448209 : Int) * (25317416714321952595474113293215092025000000 : Int) = (3857155903255540657600594254283459593307681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082E2U * q11EdgeS002G023082E2U) = N3.frac (3857155903255540657600594254283459593307681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2U ^ 2) = (q11EdgeS002G023082E2U * q11EdgeS002G023082E2U) := pow_two q11EdgeS002G023082E2U
  have hBridge8 : (q11EdgeS002G023082E2U ^ 2) = N3.frac (3857155903255540657600594254283459593307681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3857155903255540657600594254283459593307681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (4686813234431096535303094254283459593307681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082E2U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (4686813234431096535303094254283459593307681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082E2LogArgument = N3.frac (4686813234431096535303094254283459593307681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4686813234431096535303094254283459593307681 : Int) * 25317416714321952595474113293215092025000000 = (4686813234431096535303094254283459593307681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082E2U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082E2AtanArgument_exact : q11EdgeS002G023082E2U / q11EdgeS002G023082Y = q11EdgeS002G023082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G023082E2U = N3.frac (1963964333498839448209) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1963964333498839448209 : Int) * 1006328310529361041 * (910855274550000000000 : Int) = (1963964333498839448209 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082E2U / q11EdgeS002G023082Y) = N3.frac (1963964333498839448209) (910855274550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082E2AtanArgument = N3.frac (1963964333498839448209) (910855274550000000000) := rfl
  have hInt10 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1963964333498839448209 : Int) * 910855274550000000000 = (1963964333498839448209 : Int) * 910855274550000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082E2U / q11EdgeS002G023082Y) = q11EdgeS002G023082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082E2LogK : Int := -2
def q11EdgeS002G023082E2LogDown : Rat := ((814175586177 : Rat) / 1099511627776)
def q11EdgeS002G023082E2LogUp : Rat := ((407087793089 : Rat) / 549755813888)
def q11EdgeS002G023082E2LogY : Rat := ((-285336041599 : Rat) / 1913687213953)
theorem q11EdgeS002G023082E2LogK_exact : logRed q11EdgeS002G023082E2LogArgument = q11EdgeS002G023082E2LogK := by
  have hBridge1 : q11EdgeS002G023082E2LogArgument = N3.frac (4686813234431096535303094254283459593307681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5799528105523577385889915279235856340802721 : Int) * 4686813234431096535303094254283459593307681 + (-1073620795720704842768139946396149148903643 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082E2LogArgument.num = (4686813234431096535303094254283459593307681 : Int) ∧ q11EdgeS002G023082E2LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (5799528105523577385889915279235856340802721) (-1073620795720704842768139946396149148903643) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4686813234431096535303094254283459593307681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4686813234431096535303094254283459593307681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4686813234431096535303094254283459593307681 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25317416714321952595474113293215092025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25317416714321952595474113293215092025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25317416714321952595474113293215092025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3164677089290244074434264161651886503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4686813234431096535303094254283459593307681 : Int) * 8 * (3164677089290244074434264161651886503125000 : Int) = (4686813234431096535303094254283459593307681 : Int) * 25317416714321952595474113293215092025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G023082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4686813234431096535303094254283459593307681) (3164677089290244074434264161651886503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3164677089290244074434264161651886503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3164677089290244074434264161651886503124999 rfl
  have hInt42 : (4 : Int) * 3164677089290244074434264161651886503125000 < (4686813234431096535303094254283459593307681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1401731346132313308172226116242832767423042 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G023082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G023082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4686813234431096535303094254283459593307681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G023082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G023082E2LogDown_exact : rdn (q11EdgeS002G023082E2LogArgument / pow2z q11EdgeS002G023082E2LogK) = q11EdgeS002G023082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G023082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G023082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G023082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G023082E2LogArgument = N3.frac (4686813234431096535303094254283459593307681) (25317416714321952595474113293215092025000000) := rfl
  have hInt11 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4686813234431096535303094254283459593307681 : Int) * 4 * (6329354178580488148868528323303773006250000 : Int) = (4686813234431096535303094254283459593307681 : Int) * 25317416714321952595474113293215092025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082E2LogArgument / pow2z q11EdgeS002G023082E2LogK) = N3.frac (4686813234431096535303094254283459593307681) (6329354178580488148868528323303773006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6329354178580488148868528323303773006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (814175586177 : Int) * 6329354178580488148868528323303773006250000 ≤ (4686813234431096535303094254283459593307681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3821164463863326123583161351108057707497456 rfl
  have hInt19 : (4686813234431096535303094254283459593307681 : Int) * 1099511627776 < ((814175586177 : Int)+1) * 6329354178580488148868528323303773006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2508189714717162025285366972195715298752543 rfl
  have hBridge20 : (rdn (q11EdgeS002G023082E2LogArgument / pow2z q11EdgeS002G023082E2LogK)) = N3.frac (814175586177) 1099511627776 := root129_rdn_cert (814175586177 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G023082E2LogDown = N3.frac (814175586177) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (814175586177 : Int) * 1099511627776 = (814175586177 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G023082E2LogArgument / pow2z q11EdgeS002G023082E2LogK)) = q11EdgeS002G023082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G023082E2LogUp_exact : rup (q11EdgeS002G023082E2LogArgument / pow2z q11EdgeS002G023082E2LogK) = q11EdgeS002G023082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G023082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G023082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G023082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G023082E2LogArgument = N3.frac (4686813234431096535303094254283459593307681) (25317416714321952595474113293215092025000000) := rfl
  have hInt18 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4686813234431096535303094254283459593307681 : Int) * 4 * (6329354178580488148868528323303773006250000 : Int) = (4686813234431096535303094254283459593307681 : Int) * 25317416714321952595474113293215092025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G023082E2LogArgument / pow2z q11EdgeS002G023082E2LogK) = N3.frac (4686813234431096535303094254283459593307681) (6329354178580488148868528323303773006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6329354178580488148868528323303773006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((814175586178 : Int)-1) * 6329354178580488148868528323303773006250000 < (4686813234431096535303094254283459593307681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821164463863326123583161351108057707497455 rfl
  have hInt26 : (4686813234431096535303094254283459593307681 : Int) * 1099511627776 ≤ (814175586178 : Int) * 6329354178580488148868528323303773006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2508189714717162025285366972195715298752544 rfl
  have hBridge27 : (rup (q11EdgeS002G023082E2LogArgument / pow2z q11EdgeS002G023082E2LogK)) = N3.frac (814175586178) 1099511627776 := root129_rup_cert (814175586178 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G023082E2LogUp = N3.frac (407087793089) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (814175586178 : Int) * 549755813888 = (407087793089 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G023082E2LogArgument / pow2z q11EdgeS002G023082E2LogK)) = q11EdgeS002G023082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G023082E2LogY_exact : logCoordinate q11EdgeS002G023082E2LogDown = q11EdgeS002G023082E2LogY := by
  have hBridge1 : q11EdgeS002G023082E2LogDown = N3.frac (814175586177) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((814175586177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-285336041599 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082E2LogDown - (1 : Rat)) = N3.frac (-285336041599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((814175586177 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1913687213953 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082E2LogDown + (1 : Rat)) = N3.frac (1913687213953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-285336041599 : Int) * 1099511627776 * (1913687213953 : Int) = (-285336041599 : Int) * 1099511627776 * (1913687213953 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082E2LogDown - (1 : Rat)) / (q11EdgeS002G023082E2LogDown + (1 : Rat))) = N3.frac (-285336041599) (1913687213953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082E2LogDown = ((q11EdgeS002G023082E2LogDown - (1 : Rat)) / (q11EdgeS002G023082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082E2LogDown = N3.frac (-285336041599) (1913687213953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt23 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-285336041599 : Int) * 1913687213953 = (-285336041599 : Int) * 1913687213953 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082E2LogDown = q11EdgeS002G023082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082E2LogH0 : Rat := ((328522064474790661174159360044963945778600304341377559904087286405717875135530255146484368122287983698398706004117117714392116 : Rat) / 326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255)
def q11EdgeS002G023082E2LogH1 : Rat := ((30081445676468090222552408946572819473352028582810405632854094124003543553815477371264360637530133061 : Rat) / 89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695)
def q11EdgeS002G023082E2LogH2 : Rat := ((4941089579188160231085550671193991284311996409148352108540682073333452129696 : Rat) / 24312573417584527743306098719027015038721750716805396794540420148372732527855)
def q11EdgeS002G023082E2LogH3 : Rat := ((1351134503500908444528978195449576211586786157953775 : Rat) / 9294307895811397464978778560408045656737966687434933)
def q11EdgeS002G023082E2LogH4 : Rat := ((41016936191037623503039508 : Rat) / 362557676531872324590734691)
def q11EdgeS002G023082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082E2LogP1 : Rat := ((81416656635386258476801 : Rat) / 3662198752847195197886209)
def q11EdgeS002G023082E2LogP2 : Rat := ((6628671977684385270781279456060170628655193601 : Rat) / 13411699705355551897516274978943788826461712391681)
def q11EdgeS002G023082E2LogP3 : Rat := ((539684310355736358733564770577844498906655704537694706318360022150401 : Rat) / 49116309934514197461224441856620232401458082256172518776849333633076227329)
def q11EdgeS002G023082E2LogP4 : Rat := ((43939292187738219461267231252046076947583093649255023261094750380880683317296781510791347201 : Rat) / 179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761)
def q11EdgeS002G023082E2LogP5 : Rat := ((3577390264850992495216418692403417523600791570568886437668829827794426344554381103985778768796103293948988994784001 : Rat) / 658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049)
def q11EdgeS002G023082E2LogP6 : Rat := ((291259154844146762736621111024240103582521664317682271930837266508241698299942198681347541588482197906638258200587810657815815360264460801 : Rat) / 2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241)
theorem q11EdgeS002G023082E2LogH6_exact : hsum (q11EdgeS002G023082E2LogY ^ 2) 6 0 = q11EdgeS002G023082E2LogH6 := by
  have hBridge1 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt2 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge6 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge8 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082E2LogH5_exact : hsum (q11EdgeS002G023082E2LogY ^ 2) 5 1 = q11EdgeS002G023082E2LogH5 := by
  have hBridge1 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt2 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge6 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge8 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81416656635386258476801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3662198752847195197886209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH6)) = q11EdgeS002G023082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 5 0 q11EdgeS002G023082E2LogH6 q11EdgeS002G023082E2LogH5 q11EdgeS002G023082E2LogH6_exact hBridge32
theorem q11EdgeS002G023082E2LogH4_exact : hsum (q11EdgeS002G023082E2LogY ^ 2) 4 2 = q11EdgeS002G023082E2LogH4 := by
  have hBridge1 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt2 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge6 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge8 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E2LogH4 = N3.frac (41016936191037623503039508) (362557676531872324590734691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40284186281319147176748299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81416656635386258476801 : Int) * (1 : Int) * (40284186281319147176748299 : Int) = (81416656635386258476801 : Int) * 3662198752847195197886209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH5) = N3.frac (81416656635386258476801) (40284186281319147176748299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40284186281319147176748299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (362557676531872324590734691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40284186281319147176748299 + (81416656635386258476801 : Int) * 9) * (362557676531872324590734691 : Int) = (41016936191037623503039508 : Int) * 9 * 40284186281319147176748299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH5)) = N3.frac (41016936191037623503039508) (362557676531872324590734691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362557676531872324590734691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (362557676531872324590734691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41016936191037623503039508 : Int) * 362557676531872324590734691 = (41016936191037623503039508 : Int) * 362557676531872324590734691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH5)) = q11EdgeS002G023082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 4 1 q11EdgeS002G023082E2LogH5 q11EdgeS002G023082E2LogH4 q11EdgeS002G023082E2LogH5_exact hBridge32
theorem q11EdgeS002G023082E2LogH3_exact : hsum (q11EdgeS002G023082E2LogY ^ 2) 3 3 = q11EdgeS002G023082E2LogH3 := by
  have hBridge1 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt2 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge6 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge8 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E2LogH3 = N3.frac (1351134503500908444528978195449576211586786157953775) (9294307895811397464978778560408045656737966687434933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E2LogH4 = N3.frac (41016936191037623503039508) (362557676531872324590734691) := rfl
  have hInt19 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362557676531872324590734691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1327758270830199637854111222915435093819709526776419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81416656635386258476801 : Int) * (41016936191037623503039508 : Int) * (1327758270830199637854111222915435093819709526776419 : Int) = (3339461810101258096409567504877302538153804453908 : Int) * 3662198752847195197886209 * 362557676531872324590734691 := rfl
  have hBridge23 : ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH4) = N3.frac (3339461810101258096409567504877302538153804453908) (1327758270830199637854111222915435093819709526776419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1327758270830199637854111222915435093819709526776419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9294307895811397464978778560408045656737966687434933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1327758270830199637854111222915435093819709526776419 + (3339461810101258096409567504877302538153804453908 : Int) * 7) * (9294307895811397464978778560408045656737966687434933 : Int) = (1351134503500908444528978195449576211586786157953775 : Int) * 7 * 1327758270830199637854111222915435093819709526776419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH4)) = N3.frac (1351134503500908444528978195449576211586786157953775) (9294307895811397464978778560408045656737966687434933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9294307895811397464978778560408045656737966687434933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9294307895811397464978778560408045656737966687434933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1351134503500908444528978195449576211586786157953775 : Int) * 9294307895811397464978778560408045656737966687434933 = (1351134503500908444528978195449576211586786157953775 : Int) * 9294307895811397464978778560408045656737966687434933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH4)) = q11EdgeS002G023082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 3 2 q11EdgeS002G023082E2LogH4 q11EdgeS002G023082E2LogH3 q11EdgeS002G023082E2LogH4_exact hBridge32
theorem q11EdgeS002G023082E2LogH2_exact : hsum (q11EdgeS002G023082E2LogY ^ 2) 2 4 = q11EdgeS002G023082E2LogH2 := by
  have hBridge1 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt2 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge6 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge8 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E2LogH2 = N3.frac (4941089579188160231085550671193991284311996409148352108540682073333452129696) (24312573417584527743306098719027015038721750716805396794540420148372732527855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E2LogH3 = N3.frac (1351134503500908444528978195449576211586786157953775) (9294307895811397464978778560408045656737966687434933) := rfl
  have hInt19 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9294307895811397464978778560408045656737966687434933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4862514683516905548661219743805403007744350143361079358908084029674546505571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81416656635386258476801 : Int) * (1351134503500908444528978195449576211586786157953775 : Int) * (4862514683516905548661219743805403007744350143361079358908084029674546505571 : Int) = (15714979134250936484866185477717655313529253157454549926519608731781124825 : Int) * 3662198752847195197886209 * 9294307895811397464978778560408045656737966687434933 := rfl
  have hBridge23 : ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH3) = N3.frac (15714979134250936484866185477717655313529253157454549926519608731781124825) (4862514683516905548661219743805403007744350143361079358908084029674546505571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4862514683516905548661219743805403007744350143361079358908084029674546505571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24312573417584527743306098719027015038721750716805396794540420148372732527855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4862514683516905548661219743805403007744350143361079358908084029674546505571 + (15714979134250936484866185477717655313529253157454549926519608731781124825 : Int) * 5) * (24312573417584527743306098719027015038721750716805396794540420148372732527855 : Int) = (4941089579188160231085550671193991284311996409148352108540682073333452129696 : Int) * 5 * 4862514683516905548661219743805403007744350143361079358908084029674546505571 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH3)) = N3.frac (4941089579188160231085550671193991284311996409148352108540682073333452129696) (24312573417584527743306098719027015038721750716805396794540420148372732527855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24312573417584527743306098719027015038721750716805396794540420148372732527855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24312573417584527743306098719027015038721750716805396794540420148372732527855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4941089579188160231085550671193991284311996409148352108540682073333452129696 : Int) * 24312573417584527743306098719027015038721750716805396794540420148372732527855 = (4941089579188160231085550671193991284311996409148352108540682073333452129696 : Int) * 24312573417584527743306098719027015038721750716805396794540420148372732527855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH3)) = q11EdgeS002G023082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 2 3 q11EdgeS002G023082E2LogH3 q11EdgeS002G023082E2LogH2 q11EdgeS002G023082E2LogH3_exact hBridge32
theorem q11EdgeS002G023082E2LogH1_exact : hsum (q11EdgeS002G023082E2LogY ^ 2) 1 5 = q11EdgeS002G023082E2LogH1 := by
  have hBridge1 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt2 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge6 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge8 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E2LogH1 = N3.frac (30081445676468090222552408946572819473352028582810405632854094124003543553815477371264360637530133061) (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E2LogH2 = N3.frac (4941089579188160231085550671193991284311996409148352108540682073333452129696) (24312573417584527743306098719027015038721750716805396794540420148372732527855) := rfl
  have hInt19 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24312573417584527743306098719027015038721750716805396794540420148372732527855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81416656635386258476801 : Int) * (4941089579188160231085550671193991284311996409148352108540682073333452129696 : Int) * (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 : Int) = (402286993673447621326249045147527602842988168116446377857383987360373702383256104733135426459182496 : Int) * 3662198752847195197886209 * 24312573417584527743306098719027015038721750716805396794540420148372732527855 := rfl
  have hBridge23 : ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH2) = N3.frac (402286993673447621326249045147527602842988168116446377857383987360373702383256104733135426459182496) (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 + (402286993673447621326249045147527602842988168116446377857383987360373702383256104733135426459182496 : Int) * 3) * (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 : Int) = (30081445676468090222552408946572819473352028582810405632854094124003543553815477371264360637530133061 : Int) * 3 * 89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH2)) = N3.frac (30081445676468090222552408946572819473352028582810405632854094124003543553815477371264360637530133061) (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30081445676468090222552408946572819473352028582810405632854094124003543553815477371264360637530133061 : Int) * 89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 = (30081445676468090222552408946572819473352028582810405632854094124003543553815477371264360637530133061 : Int) * 89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH2)) = q11EdgeS002G023082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 1 4 q11EdgeS002G023082E2LogH2 q11EdgeS002G023082E2LogH1 q11EdgeS002G023082E2LogH2_exact hBridge32
theorem q11EdgeS002G023082E2LogH0_exact : hsum (q11EdgeS002G023082E2LogY ^ 2) 0 6 = q11EdgeS002G023082E2LogH0 := by
  have hBridge1 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt2 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge6 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge8 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082E2LogH0 = N3.frac (328522064474790661174159360044963945778600304341377559904087286405717875135530255146484368122287983698398706004117117714392116) (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082E2LogH1 = N3.frac (30081445676468090222552408946572819473352028582810405632854094124003543553815477371264360637530133061) (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695) := rfl
  have hInt19 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81416656635386258476801 : Int) * (30081445676468090222552408946572819473352028582810405632854094124003543553815477371264360637530133061 : Int) * (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 : Int) = (2449130733737027014570714804074065837663840105846385364285211418319486789882876658429866094499843793400648040205880711617861 : Int) * 3662198752847195197886209 * 89037476048383927803678479704275875611527121244081877764990130409929509554296663799593675633212851695 := rfl
  have hBridge23 : ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH1) = N3.frac (2449130733737027014570714804074065837663840105846385364285211418319486789882876658429866094499843793400648040205880711617861) (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 + (2449130733737027014570714804074065837663840105846385364285211418319486789882876658429866094499843793400648040205880711617861 : Int) * 1) * (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 : Int) = (328522064474790661174159360044963945778600304341377559904087286405717875135530255146484368122287983698398706004117117714392116 : Int) * 1 * 326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH1)) = N3.frac (328522064474790661174159360044963945778600304341377559904087286405717875135530255146484368122287983698398706004117117714392116) (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328522064474790661174159360044963945778600304341377559904087286405717875135530255146484368122287983698398706004117117714392116 : Int) * 326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 = (328522064474790661174159360044963945778600304341377559904087286405717875135530255146484368122287983698398706004117117714392116 : Int) * 326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082E2LogY ^ 2) * q11EdgeS002G023082E2LogH1)) = q11EdgeS002G023082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 0 5 q11EdgeS002G023082E2LogH1 q11EdgeS002G023082E2LogH0 q11EdgeS002G023082E2LogH1_exact hBridge32
theorem q11EdgeS002G023082E2LogP0_exact : (q11EdgeS002G023082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082E2LogP0 := by
  have hBridge1 : q11EdgeS002G023082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082E2LogP1_exact : (q11EdgeS002G023082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082E2LogP1 := by
  have hBridge1 : q11EdgeS002G023082E2LogP1 = N3.frac (81416656635386258476801) (3662198752847195197886209) := rfl
  have hBridge2 : q11EdgeS002G023082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt4 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge8 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge10 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (81416656635386258476801 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1 * 3662198752847195197886209 := rfl
  have hBridge15 : (q11EdgeS002G023082E2LogP0 * (q11EdgeS002G023082E2LogY ^ 2)) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81416656635386258476801 : Int) * 3662198752847195197886209 = (81416656635386258476801 : Int) * 3662198752847195197886209 := rfl
  have hBridge19 : (q11EdgeS002G023082E2LogP0 * (q11EdgeS002G023082E2LogY ^ 2)) = q11EdgeS002G023082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 0 q11EdgeS002G023082E2LogP0 q11EdgeS002G023082E2LogP1 q11EdgeS002G023082E2LogP0_exact hBridge19
theorem q11EdgeS002G023082E2LogP2_exact : (q11EdgeS002G023082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082E2LogP2 := by
  have hBridge1 : q11EdgeS002G023082E2LogP2 = N3.frac (6628671977684385270781279456060170628655193601) (13411699705355551897516274978943788826461712391681) := rfl
  have hBridge2 : q11EdgeS002G023082E2LogP1 = N3.frac (81416656635386258476801) (3662198752847195197886209) := rfl
  have hBridge3 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt4 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge8 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge10 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge9.trans hBridge8
  have hInt11 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13411699705355551897516274978943788826461712391681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81416656635386258476801 : Int) * (81416656635386258476801 : Int) * (13411699705355551897516274978943788826461712391681 : Int) = (6628671977684385270781279456060170628655193601 : Int) * 3662198752847195197886209 * 3662198752847195197886209 := rfl
  have hBridge15 : (q11EdgeS002G023082E2LogP1 * (q11EdgeS002G023082E2LogY ^ 2)) = N3.frac (6628671977684385270781279456060170628655193601) (13411699705355551897516274978943788826461712391681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13411699705355551897516274978943788826461712391681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13411699705355551897516274978943788826461712391681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6628671977684385270781279456060170628655193601 : Int) * 13411699705355551897516274978943788826461712391681 = (6628671977684385270781279456060170628655193601 : Int) * 13411699705355551897516274978943788826461712391681 := rfl
  have hBridge19 : (q11EdgeS002G023082E2LogP1 * (q11EdgeS002G023082E2LogY ^ 2)) = q11EdgeS002G023082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 1 q11EdgeS002G023082E2LogP1 q11EdgeS002G023082E2LogP2 q11EdgeS002G023082E2LogP1_exact hBridge19
theorem q11EdgeS002G023082E2LogP3_exact : (q11EdgeS002G023082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082E2LogP3 := by
  have hBridge1 : q11EdgeS002G023082E2LogP3 = N3.frac (539684310355736358733564770577844498906655704537694706318360022150401) (49116309934514197461224441856620232401458082256172518776849333633076227329) := rfl
  have hBridge2 : q11EdgeS002G023082E2LogP2 = N3.frac (6628671977684385270781279456060170628655193601) (13411699705355551897516274978943788826461712391681) := rfl
  have hBridge3 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt4 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge8 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge10 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge9.trans hBridge8
  have hInt11 : (13411699705355551897516274978943788826461712391681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49116309934514197461224441856620232401458082256172518776849333633076227329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6628671977684385270781279456060170628655193601 : Int) * (81416656635386258476801 : Int) * (49116309934514197461224441856620232401458082256172518776849333633076227329 : Int) = (539684310355736358733564770577844498906655704537694706318360022150401 : Int) * 13411699705355551897516274978943788826461712391681 * 3662198752847195197886209 := rfl
  have hBridge15 : (q11EdgeS002G023082E2LogP2 * (q11EdgeS002G023082E2LogY ^ 2)) = N3.frac (539684310355736358733564770577844498906655704537694706318360022150401) (49116309934514197461224441856620232401458082256172518776849333633076227329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49116309934514197461224441856620232401458082256172518776849333633076227329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49116309934514197461224441856620232401458082256172518776849333633076227329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (539684310355736358733564770577844498906655704537694706318360022150401 : Int) * 49116309934514197461224441856620232401458082256172518776849333633076227329 = (539684310355736358733564770577844498906655704537694706318360022150401 : Int) * 49116309934514197461224441856620232401458082256172518776849333633076227329 := rfl
  have hBridge19 : (q11EdgeS002G023082E2LogP2 * (q11EdgeS002G023082E2LogY ^ 2)) = q11EdgeS002G023082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 2 q11EdgeS002G023082E2LogP2 q11EdgeS002G023082E2LogP3 q11EdgeS002G023082E2LogP2_exact hBridge19
theorem q11EdgeS002G023082E2LogP4_exact : (q11EdgeS002G023082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082E2LogP4 := by
  have hBridge1 : q11EdgeS002G023082E2LogP4 = N3.frac (43939292187738219461267231252046076947583093649255023261094750380880683317296781510791347201) (179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761) := rfl
  have hBridge2 : q11EdgeS002G023082E2LogP3 = N3.frac (539684310355736358733564770577844498906655704537694706318360022150401) (49116309934514197461224441856620232401458082256172518776849333633076227329) := rfl
  have hBridge3 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt4 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge8 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge10 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge9.trans hBridge8
  have hInt11 : (49116309934514197461224441856620232401458082256172518776849333633076227329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (539684310355736358733564770577844498906655704537694706318360022150401 : Int) * (81416656635386258476801 : Int) * (179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761 : Int) = (43939292187738219461267231252046076947583093649255023261094750380880683317296781510791347201 : Int) * 49116309934514197461224441856620232401458082256172518776849333633076227329 * 3662198752847195197886209 := rfl
  have hBridge15 : (q11EdgeS002G023082E2LogP3 * (q11EdgeS002G023082E2LogY ^ 2)) = N3.frac (43939292187738219461267231252046076947583093649255023261094750380880683317296781510791347201) (179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43939292187738219461267231252046076947583093649255023261094750380880683317296781510791347201 : Int) * 179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761 = (43939292187738219461267231252046076947583093649255023261094750380880683317296781510791347201 : Int) * 179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761 := rfl
  have hBridge19 : (q11EdgeS002G023082E2LogP3 * (q11EdgeS002G023082E2LogY ^ 2)) = q11EdgeS002G023082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 3 q11EdgeS002G023082E2LogP3 q11EdgeS002G023082E2LogP4 q11EdgeS002G023082E2LogP3_exact hBridge19
theorem q11EdgeS002G023082E2LogP5_exact : (q11EdgeS002G023082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082E2LogP5 := by
  have hBridge1 : q11EdgeS002G023082E2LogP5 = N3.frac (3577390264850992495216418692403417523600791570568886437668829827794426344554381103985778768796103293948988994784001) (658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049) := rfl
  have hBridge2 : q11EdgeS002G023082E2LogP4 = N3.frac (43939292187738219461267231252046076947583093649255023261094750380880683317296781510791347201) (179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761) := rfl
  have hBridge3 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt4 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge8 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge10 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge9.trans hBridge8
  have hInt11 : (179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43939292187738219461267231252046076947583093649255023261094750380880683317296781510791347201 : Int) * (81416656635386258476801 : Int) * (658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049 : Int) = (3577390264850992495216418692403417523600791570568886437668829827794426344554381103985778768796103293948988994784001 : Int) * 179873688986634197583188847887426011336418426755720965181798243252382847584437704645643789158005761 * 3662198752847195197886209 := rfl
  have hBridge15 : (q11EdgeS002G023082E2LogP4 * (q11EdgeS002G023082E2LogY ^ 2)) = N3.frac (3577390264850992495216418692403417523600791570568886437668829827794426344554381103985778768796103293948988994784001) (658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3577390264850992495216418692403417523600791570568886437668829827794426344554381103985778768796103293948988994784001 : Int) * 658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049 = (3577390264850992495216418692403417523600791570568886437668829827794426344554381103985778768796103293948988994784001 : Int) * 658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049 := rfl
  have hBridge19 : (q11EdgeS002G023082E2LogP4 * (q11EdgeS002G023082E2LogY ^ 2)) = q11EdgeS002G023082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 4 q11EdgeS002G023082E2LogP4 q11EdgeS002G023082E2LogP5 q11EdgeS002G023082E2LogP4_exact hBridge19
theorem q11EdgeS002G023082E2LogP6_exact : (q11EdgeS002G023082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082E2LogP6 := by
  have hBridge1 : q11EdgeS002G023082E2LogP6 = N3.frac (291259154844146762736621111024240103582521664317682271930837266508241698299942198681347541588482197906638258200587810657815815360264460801) (2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241) := rfl
  have hBridge2 : q11EdgeS002G023082E2LogP5 = N3.frac (3577390264850992495216418692403417523600791570568886437668829827794426344554381103985778768796103293948988994784001) (658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049) := rfl
  have hBridge3 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hInt4 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge8 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge10 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge9.trans hBridge8
  have hInt11 : (658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3577390264850992495216418692403417523600791570568886437668829827794426344554381103985778768796103293948988994784001 : Int) * (81416656635386258476801 : Int) * (2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241 : Int) = (291259154844146762736621111024240103582521664317682271930837266508241698299942198681347541588482197906638258200587810657815815360264460801 : Int) * 658733199476876028605229586345232080688760533809153887959196111085653309789186623208190913187450787686864763563457044450049 * 3662198752847195197886209 := rfl
  have hBridge15 : (q11EdgeS002G023082E2LogP5 * (q11EdgeS002G023082E2LogY ^ 2)) = N3.frac (291259154844146762736621111024240103582521664317682271930837266508241698299942198681347541588482197906638258200587810657815815360264460801) (2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (291259154844146762736621111024240103582521664317682271930837266508241698299942198681347541588482197906638258200587810657815815360264460801 : Int) * 2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241 = (291259154844146762736621111024240103582521664317682271930837266508241698299942198681347541588482197906638258200587810657815815360264460801 : Int) * 2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241 := rfl
  have hBridge19 : (q11EdgeS002G023082E2LogP5 * (q11EdgeS002G023082E2LogY ^ 2)) = q11EdgeS002G023082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2LogY ^ 2) 5 q11EdgeS002G023082E2LogP5 q11EdgeS002G023082E2LogP6 q11EdgeS002G023082E2LogP5_exact hBridge19
def q11EdgeS002G023082E2LogPositive : QI := ⟨((-1854589908817 : Rat) / 1099511627776), ((-927294954367 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082E2LogPositive_exact : logPos q11EdgeS002G023082E2LogArgument q11EdgeS002G023082E2LogK = q11EdgeS002G023082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082E2LogArgument q11EdgeS002G023082E2LogK q11EdgeS002G023082E2LogDown q11EdgeS002G023082E2LogUp q11EdgeS002G023082E2LogY q11EdgeS002G023082E2LogH0 q11EdgeS002G023082E2LogP6 q11EdgeS002G023082E2LogPositive
    q11EdgeS002G023082E2LogDown_exact q11EdgeS002G023082E2LogUp_exact q11EdgeS002G023082E2LogY_exact q11EdgeS002G023082E2LogH0_exact q11EdgeS002G023082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E2LogDown = N3.frac (814175586177) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082E2LogUp = N3.frac (407087793089) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G023082E2LogY = N3.frac (-285336041599) (1913687213953) := rfl
  have hBridge7 : q11EdgeS002G023082E2LogH0 = N3.frac (328522064474790661174159360044963945778600304341377559904087286405717875135530255146484368122287983698398706004117117714392116) (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255) := rfl
  have hBridge8 : q11EdgeS002G023082E2LogP6 = N3.frac (291259154844146762736621111024240103582521664317682271930837266508241698299942198681347541588482197906638258200587810657815815360264460801) (2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (814175586177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814175586176 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1913687213953 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1913687213952 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-285336041599 : Int) * 1 < (0 : Int) * 1913687213953 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285336041598 rfl
  have hBridge16 : q11EdgeS002G023082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G023082E2LogY) = N3.frac (285336041599) (1913687213953) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-285336041599) (1913687213953))
  have hInt18 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-285336041599 : Int) * (328522064474790661174159360044963945778600304341377559904087286405717875135530255146484368122287983698398706004117117714392116 : Int) * (624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015 : Int) = (-93739185455168228183606649341645050943137876883545367729757764403988942811129548645400347501144393635624127046078532965421768611973633484 : Int) * 1913687213953 * 326072933741053634159588645240889879940936464235531174539802074987398388345647378488054502027788139904998057963911237002774255 := rfl
  have hBridge22 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogH0) = N3.frac (-93739185455168228183606649341645050943137876883545367729757764403988942811129548645400347501144393635624127046078532965421768611973633484) (624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-93739185455168228183606649341645050943137876883545367729757764403988942811129548645400347501144393635624127046078532965421768611973633484 : Int) * (624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015 : Int) = (-187478370910336456367213298683290101886275753767090735459515528807977885622259097290800695002288787271248254092157065930843537223947266968 : Int) * 1 * 624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogH0)) = N3.frac (-187478370910336456367213298683290101886275753767090735459515528807977885622259097290800695002288787271248254092157065930843537223947266968) (624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4616601810847923923740628481490886484737819998650545757680168257104904515308531405399199332809686310887941394519985925235979505432570635735245219457116790284673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285336041599 : Int) * (291259154844146762736621111024240103582521664317682271930837266508241698299942198681347541588482197906638258200587810657815815360264460801 : Int) * (4616601810847923923740628481490886484737819998650545757680168257104904515308531405399199332809686310887941394519985925235979505432570635735245219457116790284673 : Int) = (83106734322699043053877704415914171693186470539068902694922212327295102702458714782236505072067538961159484760167826428110869046116523358755440860799 : Int) * 1913687213953 * 2412411901583258048101815665760973110116931436437993327781492897360516451401903800677788722186415977606413032901983603775268122165552723119686474241 := rfl
  have hBridge32 : ((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) = N3.frac (83106734322699043053877704415914171693186470539068902694922212327295102702458714782236505072067538961159484760167826428110869046116523358755440860799) (4616601810847923923740628481490886484737819998650545757680168257104904515308531405399199332809686310887941394519985925235979505432570635735245219457116790284673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1913687213953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-285336041599 : Int) * (-285336041599 : Int) * (3662198752847195197886209 : Int) = (81416656635386258476801 : Int) * 1913687213953 * 1913687213953 := rfl
  have hBridge37 : (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) = N3.frac (81416656635386258476801) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G023082E2LogY ^ 2) = (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogY) := pow_two q11EdgeS002G023082E2LogY
  have hBridge39 : (q11EdgeS002G023082E2LogY ^ 2) = N3.frac (81416656635386258476801) (3662198752847195197886209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3662198752847195197886209 - (81416656635386258476801 : Int) * 1) * (3662198752847195197886209 : Int) = (3580782096211808939409408 : Int) * 1 * 3662198752847195197886209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2)) = N3.frac (3580782096211808939409408) (3662198752847195197886209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4616601810847923923740628481490886484737819998650545757680168257104904515308531405399199332809686310887941394519985925235979505432570635735245219457116790284673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3662198752847195197886209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4513967216217065312662988524246589986350513795910468241885662275195622590491905656699734167256605997380512288083732886077902765452131305047273958232578773221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3580782096211808939409408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (83106734322699043053877704415914171693186470539068902694922212327295102702458714782236505072067538961159484760167826428110869046116523358755440860799 : Int) * 3662198752847195197886209 * (4513967216217065312662988524246589986350513795910468241885662275195622590491905656699734167256605997380512288083732886077902765452131305047273958232578773221376 : Int) = (83106734322699043053877704415914171693186470539068902694922212327295102702458714782236505072067538961159484760167826428110869046116523358755440860799 : Int) * 4616601810847923923740628481490886484737819998650545757680168257104904515308531405399199332809686310887941394519985925235979505432570635735245219457116790284673 * (3580782096211808939409408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) / ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2))) = N3.frac (83106734322699043053877704415914171693186470539068902694922212327295102702458714782236505072067538961159484760167826428110869046116523358755440860799) (4513967216217065312662988524246589986350513795910468241885662275195622590491905656699734167256605997380512288083732886077902765452131305047273958232578773221376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4513967216217065312662988524246589986350513795910468241885662275195622590491905656699734167256605997380512288083732886077902765452131305047273958232578773221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2256983608108532656331494262123294993175256897955234120942831137597811295245952828349867083628302998690256144041866443038951382726065652523636979116289386610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (83106734322699043053877704415914171693186470539068902694922212327295102702458714782236505072067538961159484760167826428110869046116523358755440860799 : Int) * (2256983608108532656331494262123294993175256897955234120942831137597811295245952828349867083628302998690256144041866443038951382726065652523636979116289386610688 : Int) = (83106734322699043053877704415914171693186470539068902694922212327295102702458714782236505072067538961159484760167826428110869046116523358755440860799 : Int) * 1 * 4513967216217065312662988524246589986350513795910468241885662275195622590491905656699734167256605997380512288083732886077902765452131305047273958232578773221376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) / ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2)))) = N3.frac (83106734322699043053877704415914171693186470539068902694922212327295102702458714782236505072067538961159484760167826428110869046116523358755440860799) (2256983608108532656331494262123294993175256897955234120942831137597811295245952828349867083628302998690256144041866443038951382726065652523636979116289386610688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G023082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G023082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G023082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G023082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((407087793089 : Int) * 1099511627776 - (814175586177 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G023082E2LogUp - q11EdgeS002G023082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (814175586177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (814175586177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (814175586177 : Int) = (1 : Int) * 1099511627776 * (814175586177 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G023082E2LogUp - q11EdgeS002G023082E2LogDown) / q11EdgeS002G023082E2LogDown) = N3.frac (1) (814175586177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2256983608108532656331494262123294993175256897955234120942831137597811295245952828349867083628302998690256144041866443038951382726065652523636979116289386610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-187478370910336456367213298683290101886275753767090735459515528807977885622259097290800695002288787271248254092157065930843537223947266968 : Int) * 2256983608108532656331494262123294993175256897955234120942831137597811295245952828349867083628302998690256144041866443038951382726065652523636979116289386610688 - (83106734322699043053877704415914171693186470539068902694922212327295102702458714782236505072067538961159484760167826428110869046116523358755440860799 : Int) * 624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015) * (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 : Int) = (-111886532344160877696666101299230461614888818813570010912412146275039861739665735105797671030011105112719138156503248556938610333362755567638004991565252679837659 : Int) * 624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015 * 2256983608108532656331494262123294993175256897955234120942831137597811295245952828349867083628302998690256144041866443038951382726065652523636979116289386610688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) / ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2))))) = N3.frac (-111886532344160877696666101299230461614888818813570010912412146275039861739665735105797671030011105112719138156503248556938610333362755567638004991565252679837659) (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G023082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-111886532344160877696666101299230461614888818813570010912412146275039861739665735105797671030011105112719138156503248556938610333362755567638004991565252679837659 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520) * (35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000 : Int) = (-59904645389481231157401128171304249622759194306723705124655925648216834927717147947114302191787416584809124547622500591107410178202457181093037804077706993433238053356654080747 : Int) * 372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) / ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2))))) + ((q11EdgeS002G023082E2LogK : Rat) * L2.hi)) = N3.frac (-59904645389481231157401128171304249622759194306723705124655925648216834927717147947114302191787416584809124547622500591107410178202457181093037804077706993433238053356654080747) (35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2256983608108532656331494262123294993175256897955234120942831137597811295245952828349867083628302998690256144041866443038951382726065652523636979116289386610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-187478370910336456367213298683290101886275753767090735459515528807977885622259097290800695002288787271248254092157065930843537223947266968 : Int) * 2256983608108532656331494262123294993175256897955234120942831137597811295245952828349867083628302998690256144041866443038951382726065652523636979116289386610688 + (83106734322699043053877704415914171693186470539068902694922212327295102702458714782236505072067538961159484760167826428110869046116523358755440860799 : Int) * 624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015) * (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 : Int) = (-111886532316735655370175417091450819157637142154818475634519408385715531671658351213986295151873058438936850299320618586083227612086168782419552283175957195773989 : Int) * 624001604116398098693608905091572246898643362436680279396151599790682809376864276512963125476776674441731915644832898958828946182745180015 * 2256983608108532656331494262123294993175256897955234120942831137597811295245952828349867083628302998690256144041866443038951382726065652523636979116289386610688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) / ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2))))) = N3.frac (-111886532316735655370175417091450819157637142154818475634519408385715531671658351213986295151873058438936850299320618586083227612086168782419552283175957195773989) (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (814175586177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-111886532316735655370175417091450819157637142154818475634519408385715531671658351213986295151873058438936850299320618586083227612086168782419552283175957195773989 : Int) * 814175586177 + (1 : Int) * 372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520) * (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 : Int) = (-111886532316278257357190846414338391540087033024467386880440173540563170925101071109575323980604130004764826794386580802993053651141009482270127713547616666376229 : Int) * 372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 * 814175586177 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) / ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2))))) + ((q11EdgeS002G023082E2LogUp - q11EdgeS002G023082E2LogDown) / q11EdgeS002G023082E2LogDown)) = N3.frac (-111886532316278257357190846414338391540087033024467386880440173540563170925101071109575323980604130004764826794386580802993053651141009482270127713547616666376229) (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G023082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-111886532316278257357190846414338391540087033024467386880440173540563170925101071109575323980604130004764826794386580802993053651141009482270127713547616666376229 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520) * (35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000 : Int) = (-59904645386822137268143691468998657481475092925841126143283110753464149564474445627813686425563686541272960502315912633390149702113402881588687977806913300005748753286046371093 : Int) * 372402295337907888294696553250343673873917388162613629955567137703638863715582216677728068798669994783892263766907963101426978149800832666400101554187748790763520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) / ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2))))) + ((q11EdgeS002G023082E2LogUp - q11EdgeS002G023082E2LogDown) / q11EdgeS002G023082E2LogDown)) + ((q11EdgeS002G023082E2LogK : Rat) * L2.lo)) = N3.frac (-59904645386822137268143691468998657481475092925841126143283110753464149564474445627813686425563686541272960502315912633390149702113402881588687977806913300005748753286046371093) (35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1854589908817 : Int) * 35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000 ≤ (-59904645389481231157401128171304249622759194306723705124655925648216834927717147947114302191787416584809124547622500591107410178202457181093037804077706993433238053356654080747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16107336882623169461427825896040551426459740416669430030678310063647975051479359519693228763786976118314216955317641708820776552005927066934638631303747955319730996913087971328 rfl
  have hInt115 : (-59904645389481231157401128171304249622759194306723705124655925648216834927717147947114302191787416584809124547622500591107410178202457181093037804077706993433238053356654080747 : Int) * 1099511627776 < ((-1854589908817 : Int)+1) * 35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19407713560826603210719596250789404043998994874107168895443128697456500324228478221941909633302981575156953829337735021280520650085369383336977498970809996680269003086912028671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) / ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2))))) + ((q11EdgeS002G023082E2LogK : Rat) * L2.hi))) = N3.frac (-1854589908817) 1099511627776 := root129_rdn_cert (-1854589908817 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1854589908734 : Int)-1) * 35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000 < (-59904645386822137268143691468998657481475092925841126143283110753464149564474445627813686425563686541272960502315912633390149702113402881588687977806913300005748753286046371093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27577851106400718810646357306819883012457229903096006133383536339234459090667207705394780969253521831689750979801277076579225164998725620205297576723868836776525572117817720831 rfl
  have hInt119 : (-59904645386822137268143691468998657481475092925841126143283110753464149564474445627813686425563686541272960502315912633390149702113402881588687977806913300005748753286046371093 : Int) * 1099511627776 ≤ (-1854589908734 : Int) * 35515050443449772672147422146829955470458735290776598926121438761104475375707837741635138397089957693471170784655376730101297202091296450271616130274557952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7937199337049053861501064840010072458001505387680592792737902421870016285040630036240357427836435861781419804854099653522072037092570830066318553550689115223474427882182279168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) / ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2))))) + ((q11EdgeS002G023082E2LogUp - q11EdgeS002G023082E2LogDown) / q11EdgeS002G023082E2LogDown)) + ((q11EdgeS002G023082E2LogK : Rat) * L2.lo))) = N3.frac (-1854589908734) 1099511627776 := root129_rup_cert (-1854589908734 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G023082E2LogPositive.lo = N3.frac (-1854589908817) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G023082E2LogPositive.hi = N3.frac (-927294954367) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1854589908817 : Int) * 1099511627776 = (-1854589908817 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) / ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2))))) + ((q11EdgeS002G023082E2LogK : Rat) * L2.hi))) = q11EdgeS002G023082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1854589908734 : Int) * 549755813888 = (-927294954367 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G023082E2LogY * q11EdgeS002G023082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082E2LogY) * q11EdgeS002G023082E2LogP6) / ((1 : Rat) - (q11EdgeS002G023082E2LogY ^ 2))))) + ((q11EdgeS002G023082E2LogUp - q11EdgeS002G023082E2LogDown) / q11EdgeS002G023082E2LogDown)) + ((q11EdgeS002G023082E2LogK : Rat) * L2.lo))) = q11EdgeS002G023082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G023082E2LogValue : QI := ⟨((-1854589908817 : Rat) / 1099511627776), ((-927294954367 : Rat) / 549755813888)⟩
theorem q11EdgeS002G023082E2LogValue_exact : logI q11EdgeS002G023082E2LogArgument = q11EdgeS002G023082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082E2LogArgument q11EdgeS002G023082E2LogK q11EdgeS002G023082E2LogPositive q11EdgeS002G023082E2LogValue q11EdgeS002G023082E2LogK_exact q11EdgeS002G023082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E2LogArgument = N3.frac (4686813234431096535303094254283459593307681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (4686813234431096535303094254283459593307681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4686813234431096535303094254283459593307680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082E2LogPositive.lo = N3.frac (-1854589908817) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G023082E2LogPositive.hi = N3.frac (-927294954367) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G023082E2LogValue.lo = N3.frac (-1854589908817) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G023082E2LogValue.hi = N3.frac (-927294954367) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1854589908817 : Int) * 1099511627776 = (-1854589908817 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G023082E2LogPositive.lo = q11EdgeS002G023082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-927294954367 : Int) * 549755813888 = (-927294954367 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G023082E2LogPositive.hi = q11EdgeS002G023082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082E2AtanMagnitude : Rat := ((1963964333498839448209 : Rat) / 910855274550000000000)
def q11EdgeS002G023082E2AtanReduced : Rat := ((910855274550000000000 : Rat) / 1963964333498839448209)
def q11EdgeS002G023082E2AtanRatio : Rat := ((-142253784398839448209 : Rat) / 4838783941547678896418)
def q11EdgeS002G023082E2AtanDown : Rat := ((-32324173167 : Rat) / 1099511627776)
def q11EdgeS002G023082E2AtanUp : Rat := ((-16162086583 : Rat) / 549755813888)
def q11EdgeS002G023082E2AtanIndex : Nat := 2
theorem q11EdgeS002G023082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082E2AtanArgument = q11EdgeS002G023082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082E2AtanArgument = N3.frac (1963964333498839448209) (910855274550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (0 : Int) * 910855274550000000000 ≤ (1963964333498839448209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1963964333498839448209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082E2AtanMagnitude = N3.frac (1963964333498839448209) (910855274550000000000) := rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1963964333498839448209 : Int) * 910855274550000000000 = (1963964333498839448209 : Int) * 910855274550000000000 := rfl
  have hBridge11 : q11EdgeS002G023082E2AtanArgument = q11EdgeS002G023082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082E2AtanMagnitude = q11EdgeS002G023082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G023082E2AtanMagnitude = N3.frac (1963964333498839448209) (910855274550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt5 : (1 : Int) * 910855274550000000000 < (1963964333498839448209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1053109058948839448208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (910855274550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1963964333498839448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1963964333498839448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 910855274550000000000 * (1963964333498839448209 : Int) = (910855274550000000000 : Int) * 1 * (1963964333498839448209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082E2AtanMagnitude) = N3.frac (910855274550000000000) (1963964333498839448209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082E2AtanReduced = N3.frac (910855274550000000000) (1963964333498839448209) := rfl
  have hInt14 : (1963964333498839448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1963964333498839448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (910855274550000000000 : Int) * 1963964333498839448209 = (910855274550000000000 : Int) * 1963964333498839448209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082E2AtanMagnitude) = q11EdgeS002G023082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082E2AtanIndex_exact : atIdx q11EdgeS002G023082E2AtanReduced = q11EdgeS002G023082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G023082E2AtanReduced = N3.frac (910855274550000000000) (1963964333498839448209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1963964333498839448209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1963964333498839448208 rfl
  have hInt12 : (1 : Int) * 1963964333498839448209 ≤ (910855274550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5322877862901160551791 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G023082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1963964333498839448209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1963964333498839448208 rfl
  have hInt24 : (3 : Int) * 1963964333498839448209 ≤ (910855274550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1394949195903481655373 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G023082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1963964333498839448209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1963964333498839448208 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (910855274550000000000 : Int) * 8 < (5 : Int) * 1963964333498839448209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2532979471094197241044 rfl
  have hBridge37 : q11EdgeS002G023082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G023082E2AtanIndex]
theorem q11EdgeS002G023082E2AtanRatio_exact : (q11EdgeS002G023082E2AtanReduced - (q11EdgeS002G023082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082E2AtanReduced * ((q11EdgeS002G023082E2AtanIndex : Rat) / 4)) = q11EdgeS002G023082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G023082E2AtanReduced = N3.frac (910855274550000000000) (1963964333498839448209) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G023082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G023082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G023082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1963964333498839448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3927928666997678896418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((910855274550000000000 : Int) * 2 - (1 : Int) * 1963964333498839448209) * (3927928666997678896418 : Int) = (-142253784398839448209 : Int) * 1963964333498839448209 * 2 := rfl
  have hBridge16 : (q11EdgeS002G023082E2AtanReduced - ((q11EdgeS002G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-142253784398839448209) (3927928666997678896418) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1963964333498839448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1963964333498839448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (910855274550000000000 : Int) * (1 : Int) * (1963964333498839448209 : Int) = (455427637275000000000 : Int) * 1963964333498839448209 * 2 := rfl
  have hBridge22 : (q11EdgeS002G023082E2AtanReduced * ((q11EdgeS002G023082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (455427637275000000000) (1963964333498839448209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1963964333498839448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1963964333498839448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1963964333498839448209 + (455427637275000000000 : Int) * 1) * (1963964333498839448209 : Int) = (2419391970773839448209 : Int) * 1 * 1963964333498839448209 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082E2AtanReduced * ((q11EdgeS002G023082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2419391970773839448209) (1963964333498839448209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3927928666997678896418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1963964333498839448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4838783941547678896418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2419391970773839448209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-142253784398839448209 : Int) * 1963964333498839448209 * (4838783941547678896418 : Int) = (-142253784398839448209 : Int) * 3927928666997678896418 * (2419391970773839448209 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082E2AtanReduced - ((q11EdgeS002G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082E2AtanReduced * ((q11EdgeS002G023082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-142253784398839448209) (4838783941547678896418) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082E2AtanRatio = N3.frac (-142253784398839448209) (4838783941547678896418) := rfl
  have hInt35 : (4838783941547678896418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4838783941547678896418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-142253784398839448209 : Int) * 4838783941547678896418 = (-142253784398839448209 : Int) * 4838783941547678896418 := rfl
  have hBridge38 : ((q11EdgeS002G023082E2AtanReduced - ((q11EdgeS002G023082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082E2AtanReduced * ((q11EdgeS002G023082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082E2AtanDown_exact : rdn q11EdgeS002G023082E2AtanRatio = q11EdgeS002G023082E2AtanDown := by
  have hBridge1 : q11EdgeS002G023082E2AtanRatio = N3.frac (-142253784398839448209) (4838783941547678896418) := rfl
  have hInt2 : 0 < (4838783941547678896418 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-32324173167 : Int) * 4838783941547678896418 ≤ (-142253784398839448209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2621863329167650162622 rfl
  have hInt4 : (-142253784398839448209 : Int) * 1099511627776 < ((-32324173167 : Int)+1) * 4838783941547678896418 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2216920612380028733795 rfl
  have hBridge5 : (rdn q11EdgeS002G023082E2AtanRatio) = N3.frac (-32324173167) 1099511627776 := root129_rdn_cert (-32324173167 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32324173167 : Int) * 1099511627776 = (-32324173167 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082E2AtanRatio) = q11EdgeS002G023082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082E2AtanUp_exact : rup q11EdgeS002G023082E2AtanRatio = q11EdgeS002G023082E2AtanUp := by
  have hBridge1 : q11EdgeS002G023082E2AtanRatio = N3.frac (-142253784398839448209) (4838783941547678896418) := rfl
  have hInt2 : 0 < (4838783941547678896418 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-32324173166 : Int)-1) * 4838783941547678896418 < (-142253784398839448209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2621863329167650162621 rfl
  have hInt4 : (-142253784398839448209 : Int) * 1099511627776 ≤ (-32324173166 : Int) * 4838783941547678896418 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2216920612380028733796 rfl
  have hBridge5 : (rup q11EdgeS002G023082E2AtanRatio) = N3.frac (-32324173166) 1099511627776 := root129_rup_cert (-32324173166 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082E2AtanUp = N3.frac (-16162086583) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32324173166 : Int) * 549755813888 = (-16162086583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082E2AtanRatio) = q11EdgeS002G023082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082E2AtanH0 : Rat := ((90352721668910851278922833516956740955848381047030314769920752212256981013414195955885987477470281357458853448495807894807 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G023082E2AtanH1 : Rat := ((74720802200508974335516656995759463356376858561589676974657913289852894633857237196459485870621531 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G023082E2AtanH2 : Rat := ((12360299316596398781466393311277521226082909273444390881129624421337132887 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G023082E2AtanH3 : Rat := ((1460519883018212446508623313360589975267531660981 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G023082E2AtanH4 : Rat := ((1208070940565686281498085 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G023082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082E2AtanP1 : Rat := ((1044852170930202809889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G023082E2AtanP2 : Rat := ((1091716059097557749770515485785391076192321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G023082E2AtanP3 : Rat := ((1140681894387448802321533907755451470059740551287412685164662369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G023082E2AtanP4 : Rat := ((1191843953691502205218268155620481845268321431156995853281693479743902170291779367041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G023082E2AtanP5 : Rat := ((1245300742424602184355143351597431109386671620350597042403054468607819683599263107732953875189172075468449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G023082E2AtanP6 : Rat := ((1301155184183338903470434364187810402213498706306321945205871480315171422952715080157598108864323822899611970212615225764692161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G023082E2AtanH6_exact : hsum (-q11EdgeS002G023082E2AtanDown ^ 2) 6 0 = q11EdgeS002G023082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge8 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (-1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082E2AtanH5_exact : hsum (-q11EdgeS002G023082E2AtanDown ^ 2) 5 1 = q11EdgeS002G023082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge8 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (-1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1044852170930202809889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH6)) = q11EdgeS002G023082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E2AtanDown ^ 2) 5 0 q11EdgeS002G023082E2AtanH6 q11EdgeS002G023082E2AtanH5 q11EdgeS002G023082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_775419969026f0e6 : q11EdgeS002G023082E2AtanH4 = N3.frac (1208070940565686281498085) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanH4_exact : hsum (-q11EdgeS002G023082E2AtanDown ^ 2) 4 2 = q11EdgeS002G023082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge8 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (-1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E2AtanH4 = N3.frac (1208070940565686281498085) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_775419969026f0e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1044852170930202809889 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-94986560993654800899 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH5) = N3.frac (-94986560993654800899) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-94986560993654800899 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208070940565686281498085 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH5)) = N3.frac (1208070940565686281498085) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208070940565686281498085 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208070940565686281498085 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH5)) = q11EdgeS002G023082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E2AtanDown ^ 2) 4 1 q11EdgeS002G023082E2AtanH5 q11EdgeS002G023082E2AtanH4 q11EdgeS002G023082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_98631cea4c89b76a : q11EdgeS002G023082E2AtanH3 = N3.frac (1460519883018212446508623313360589975267531660981) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanH3_exact : hsum (-q11EdgeS002G023082E2AtanDown ^ 2) 3 3 = q11EdgeS002G023082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge8 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (-1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E2AtanH3 = N3.frac (1460519883018212446508623313360589975267531660981) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_98631cea4c89b76a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E2AtanH4 = N3.frac (1208070940565686281498085) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_775419969026f0e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1044852170930202809889 : Int) * (1208070940565686281498085 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-140250616098638813580217050813292055485840285 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH4) = N3.frac (-140250616098638813580217050813292055485840285) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-140250616098638813580217050813292055485840285 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1460519883018212446508623313360589975267531660981 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH4)) = N3.frac (1460519883018212446508623313360589975267531660981) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1460519883018212446508623313360589975267531660981 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1460519883018212446508623313360589975267531660981 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH4)) = q11EdgeS002G023082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E2AtanDown ^ 2) 3 2 q11EdgeS002G023082E2AtanH4 q11EdgeS002G023082E2AtanH3 q11EdgeS002G023082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b82ff7c9e83b7809 : q11EdgeS002G023082E2AtanH2 = N3.frac (12360299316596398781466393311277521226082909273444390881129624421337132887) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanH2_exact : hsum (-q11EdgeS002G023082E2AtanDown ^ 2) 2 4 = q11EdgeS002G023082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge8 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (-1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E2AtanH2 = N3.frac (12360299316596398781466393311277521226082909273444390881129624421337132887) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b82ff7c9e83b7809
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E2AtanH3 = N3.frac (1460519883018212446508623313360589975267531660981) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_98631cea4c89b76a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-1044852170930202809889 : Int) * (1460519883018212446508623313360589975267531660981 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-1526027370458305123337838784581676941895600936988365144323797542241109 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH3) = N3.frac (-1526027370458305123337838784581676941895600936988365144323797542241109) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-1526027370458305123337838784581676941895600936988365144323797542241109 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12360299316596398781466393311277521226082909273444390881129624421337132887 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH3)) = N3.frac (12360299316596398781466393311277521226082909273444390881129624421337132887) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12360299316596398781466393311277521226082909273444390881129624421337132887 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12360299316596398781466393311277521226082909273444390881129624421337132887 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH3)) = q11EdgeS002G023082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E2AtanDown ^ 2) 2 3 q11EdgeS002G023082E2AtanH3 q11EdgeS002G023082E2AtanH2 q11EdgeS002G023082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_16e38fe328f1d35c : q11EdgeS002G023082E2AtanH1 = N3.frac (74720802200508974335516656995759463356376858561589676974657913289852894633857237196459485870621531) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanH1_exact : hsum (-q11EdgeS002G023082E2AtanDown ^ 2) 1 5 = q11EdgeS002G023082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge8 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (-1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E2AtanH1 = N3.frac (74720802200508974335516656995759463356376858561589676974657913289852894633857237196459485870621531) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16e38fe328f1d35c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E2AtanH2 = N3.frac (12360299316596398781466393311277521226082909273444390881129624421337132887) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b82ff7c9e83b7809
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1044852170930202809889 : Int) * (12360299316596398781466393311277521226082909273444390881129624421337132887 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-12914685574292849436367573391620218239266573631056657829514327974931922821727351448062390719543 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH2) = N3.frac (-12914685574292849436367573391620218239266573631056657829514327974931922821727351448062390719543) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-12914685574292849436367573391620218239266573631056657829514327974931922821727351448062390719543 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74720802200508974335516656995759463356376858561589676974657913289852894633857237196459485870621531 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH2)) = N3.frac (74720802200508974335516656995759463356376858561589676974657913289852894633857237196459485870621531) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74720802200508974335516656995759463356376858561589676974657913289852894633857237196459485870621531 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74720802200508974335516656995759463356376858561589676974657913289852894633857237196459485870621531 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH2)) = q11EdgeS002G023082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E2AtanDown ^ 2) 1 4 q11EdgeS002G023082E2AtanH2 q11EdgeS002G023082E2AtanH1 q11EdgeS002G023082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0cb016e31a35a27b : q11EdgeS002G023082E2AtanH0 = N3.frac (90352721668910851278922833516956740955848381047030314769920752212256981013414195955885987477470281357458853448495807894807) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanH0_exact : hsum (-q11EdgeS002G023082E2AtanDown ^ 2) 0 6 = q11EdgeS002G023082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge8 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (-1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082E2AtanH0 = N3.frac (90352721668910851278922833516956740955848381047030314769920752212256981013414195955885987477470281357458853448495807894807) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cb016e31a35a27b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082E2AtanH1 = N3.frac (74720802200508974335516656995759463356376858561589676974657913289852894633857237196459485870621531) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16e38fe328f1d35c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1044852170930202809889 : Int) * (74720802200508974335516656995759463356376858561589676974657913289852894633857237196459485870621531 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-26024064130949359034337503148674645691321701992508179152325266665685757175245856151599887334542742797757570550354373353 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH1) = N3.frac (-26024064130949359034337503148674645691321701992508179152325266665685757175245856151599887334542742797757570550354373353) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-26024064130949359034337503148674645691321701992508179152325266665685757175245856151599887334542742797757570550354373353 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90352721668910851278922833516956740955848381047030314769920752212256981013414195955885987477470281357458853448495807894807 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH1)) = N3.frac (90352721668910851278922833516956740955848381047030314769920752212256981013414195955885987477470281357458853448495807894807) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90352721668910851278922833516956740955848381047030314769920752212256981013414195955885987477470281357458853448495807894807 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90352721668910851278922833516956740955848381047030314769920752212256981013414195955885987477470281357458853448495807894807 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082E2AtanDown ^ 2)) * q11EdgeS002G023082E2AtanH1)) = q11EdgeS002G023082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082E2AtanDown ^ 2) 0 5 q11EdgeS002G023082E2AtanH1 q11EdgeS002G023082E2AtanH0 q11EdgeS002G023082E2AtanH1_exact hBridge33
theorem q11EdgeS002G023082E2AtanP0_exact : (q11EdgeS002G023082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G023082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f234e8813b6a9113 : q11EdgeS002G023082E2AtanP1 = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanP1_exact : (q11EdgeS002G023082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G023082E2AtanP1 = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f234e8813b6a9113
  have hBridge2 : q11EdgeS002G023082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge10 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1044852170930202809889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E2AtanP0 * (q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1044852170930202809889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1044852170930202809889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E2AtanP0 * (q11EdgeS002G023082E2AtanDown ^ 2)) = q11EdgeS002G023082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2AtanDown ^ 2) 0 q11EdgeS002G023082E2AtanP0 q11EdgeS002G023082E2AtanP1 q11EdgeS002G023082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_960f8066e2221d19 : q11EdgeS002G023082E2AtanP2 = N3.frac (1091716059097557749770515485785391076192321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanP2_exact : (q11EdgeS002G023082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G023082E2AtanP2 = N3.frac (1091716059097557749770515485785391076192321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_960f8066e2221d19
  have hBridge2 : q11EdgeS002G023082E2AtanP1 = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f234e8813b6a9113
  have hBridge3 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge10 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1044852170930202809889 : Int) * (1044852170930202809889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1091716059097557749770515485785391076192321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E2AtanP1 * (q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (1091716059097557749770515485785391076192321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1091716059097557749770515485785391076192321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1091716059097557749770515485785391076192321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E2AtanP1 * (q11EdgeS002G023082E2AtanDown ^ 2)) = q11EdgeS002G023082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2AtanDown ^ 2) 1 q11EdgeS002G023082E2AtanP1 q11EdgeS002G023082E2AtanP2 q11EdgeS002G023082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc65a10ca7fa2ad9 : q11EdgeS002G023082E2AtanP3 = N3.frac (1140681894387448802321533907755451470059740551287412685164662369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanP3_exact : (q11EdgeS002G023082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G023082E2AtanP3 = N3.frac (1140681894387448802321533907755451470059740551287412685164662369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc65a10ca7fa2ad9
  have hBridge2 : q11EdgeS002G023082E2AtanP2 = N3.frac (1091716059097557749770515485785391076192321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_960f8066e2221d19
  have hBridge3 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge10 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1091716059097557749770515485785391076192321 : Int) * (1044852170930202809889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1140681894387448802321533907755451470059740551287412685164662369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E2AtanP2 * (q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (1140681894387448802321533907755451470059740551287412685164662369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1140681894387448802321533907755451470059740551287412685164662369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1140681894387448802321533907755451470059740551287412685164662369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E2AtanP2 * (q11EdgeS002G023082E2AtanDown ^ 2)) = q11EdgeS002G023082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2AtanDown ^ 2) 2 q11EdgeS002G023082E2AtanP2 q11EdgeS002G023082E2AtanP3 q11EdgeS002G023082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ed1eb53fd39a0071 : q11EdgeS002G023082E2AtanP4 = N3.frac (1191843953691502205218268155620481845268321431156995853281693479743902170291779367041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanP4_exact : (q11EdgeS002G023082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G023082E2AtanP4 = N3.frac (1191843953691502205218268155620481845268321431156995853281693479743902170291779367041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed1eb53fd39a0071
  have hBridge2 : q11EdgeS002G023082E2AtanP3 = N3.frac (1140681894387448802321533907755451470059740551287412685164662369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc65a10ca7fa2ad9
  have hBridge3 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge10 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1140681894387448802321533907755451470059740551287412685164662369 : Int) * (1044852170930202809889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1191843953691502205218268155620481845268321431156995853281693479743902170291779367041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E2AtanP3 * (q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (1191843953691502205218268155620481845268321431156995853281693479743902170291779367041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1191843953691502205218268155620481845268321431156995853281693479743902170291779367041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1191843953691502205218268155620481845268321431156995853281693479743902170291779367041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E2AtanP3 * (q11EdgeS002G023082E2AtanDown ^ 2)) = q11EdgeS002G023082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2AtanDown ^ 2) 3 q11EdgeS002G023082E2AtanP3 q11EdgeS002G023082E2AtanP4 q11EdgeS002G023082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_559e5e7b4ec262ae : q11EdgeS002G023082E2AtanP5 = N3.frac (1245300742424602184355143351597431109386671620350597042403054468607819683599263107732953875189172075468449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanP5_exact : (q11EdgeS002G023082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G023082E2AtanP5 = N3.frac (1245300742424602184355143351597431109386671620350597042403054468607819683599263107732953875189172075468449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_559e5e7b4ec262ae
  have hBridge2 : q11EdgeS002G023082E2AtanP4 = N3.frac (1191843953691502205218268155620481845268321431156995853281693479743902170291779367041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ed1eb53fd39a0071
  have hBridge3 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge10 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1191843953691502205218268155620481845268321431156995853281693479743902170291779367041 : Int) * (1044852170930202809889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1245300742424602184355143351597431109386671620350597042403054468607819683599263107732953875189172075468449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E2AtanP4 * (q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (1245300742424602184355143351597431109386671620350597042403054468607819683599263107732953875189172075468449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1245300742424602184355143351597431109386671620350597042403054468607819683599263107732953875189172075468449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1245300742424602184355143351597431109386671620350597042403054468607819683599263107732953875189172075468449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E2AtanP4 * (q11EdgeS002G023082E2AtanDown ^ 2)) = q11EdgeS002G023082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2AtanDown ^ 2) 4 q11EdgeS002G023082E2AtanP4 q11EdgeS002G023082E2AtanP5 q11EdgeS002G023082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b38538e33fe66482 : q11EdgeS002G023082E2AtanP6 = N3.frac (1301155184183338903470434364187810402213498706306321945205871480315171422952715080157598108864323822899611970212615225764692161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanP6_exact : (q11EdgeS002G023082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G023082E2AtanP6 = N3.frac (1301155184183338903470434364187810402213498706306321945205871480315171422952715080157598108864323822899611970212615225764692161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b38538e33fe66482
  have hBridge2 : q11EdgeS002G023082E2AtanP5 = N3.frac (1245300742424602184355143351597431109386671620350597042403054468607819683599263107732953875189172075468449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_559e5e7b4ec262ae
  have hBridge3 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32324173167 : Int) * (-32324173167 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1044852170930202809889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082E2AtanDown ^ 2) = (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanDown) := pow_two q11EdgeS002G023082E2AtanDown
  have hBridge10 : (q11EdgeS002G023082E2AtanDown ^ 2) = N3.frac (1044852170930202809889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1245300742424602184355143351597431109386671620350597042403054468607819683599263107732953875189172075468449 : Int) * (1044852170930202809889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1301155184183338903470434364187810402213498706306321945205871480315171422952715080157598108864323822899611970212615225764692161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082E2AtanP5 * (q11EdgeS002G023082E2AtanDown ^ 2)) = N3.frac (1301155184183338903470434364187810402213498706306321945205871480315171422952715080157598108864323822899611970212615225764692161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1301155184183338903470434364187810402213498706306321945205871480315171422952715080157598108864323822899611970212615225764692161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1301155184183338903470434364187810402213498706306321945205871480315171422952715080157598108864323822899611970212615225764692161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082E2AtanP5 * (q11EdgeS002G023082E2AtanDown ^ 2)) = q11EdgeS002G023082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082E2AtanDown ^ 2) 5 q11EdgeS002G023082E2AtanP5 q11EdgeS002G023082E2AtanP6 q11EdgeS002G023082E2AtanP5_exact hBridge19
def q11EdgeS002G023082E2AtanSeries : QI := ⟨((-3530760969265825911015368441725789402350302463360899442107573121333076468107299740347219556408347776131845530762538904967586888219820476279551848927833427809 : Rat) / (35 * 2 ^ 520)), ((-3530760969156564711527838437908376435196631239914313670758921157196827375654405478439312659942834351042480689885748926441111901283241072085460631368051650719 : Rat) / (35 * 2 ^ 520))⟩
def q11EdgeS002G023082E2AtanShifted : QI := ⟨((4975229444992749491437956078204463856874745079551739743311171751353731202509651692490548950905136475748914161094279491498396636224217296909229469775072203906137319777957999 : Rat) / (3337860107421875 * 2 ^ 520)), ((995045889000633890284502530850657225971770886474436963719814670283578060744188360280863809006080937537201762932287551002746680920417386673901803156632193206549425272560413 : Rat) / (667572021484375 * 2 ^ 520))⟩
def q11EdgeS002G023082E2AtanPositive : QI := ⟨((2604235071133087466354653433075589620481909426490897388710299133395150323744498765221639057769348332313097666127207879364033305942011843381592178502826228571769909573149923 : Rat) / (667572021484375 * 2 ^ 520)), ((13021175355675857291815108077064952858118887304969415004003188502845664353749741533963647724409091678213040210818900983085643815060161154610901740511772899363892603683407761 : Rat) / (3337860107421875 * 2 ^ 520))⟩
def q11EdgeS002G023082E2AtanValue : QI := ⟨((1249637754489 : Rat) / 1099511627776), ((1249637754491 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9ee0fdd42db145de : q11EdgeS002G023082E2AtanSeries.lo = N3.frac (-3530760969265825911015368441725789402350302463360899442107573121333076468107299740347219556408347776131845530762538904967586888219820476279551848927833427809) (((35 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8cf7b6967535a3c : q11EdgeS002G023082E2AtanSeries.hi = N3.frac (-3530760969156564711527838437908376435196631239914313670758921157196827375654405478439312659942834351042480689885748926441111901283241072085460631368051650719) (((35 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanSeries_exact : atser q11EdgeS002G023082E2AtanRatio = q11EdgeS002G023082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082E2AtanRatio q11EdgeS002G023082E2AtanDown q11EdgeS002G023082E2AtanUp q11EdgeS002G023082E2AtanH0 q11EdgeS002G023082E2AtanP6 q11EdgeS002G023082E2AtanSeries
    q11EdgeS002G023082E2AtanDown_exact q11EdgeS002G023082E2AtanUp_exact q11EdgeS002G023082E2AtanH0_exact q11EdgeS002G023082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E2AtanDown = N3.frac (-32324173167) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G023082E2AtanUp = N3.frac (-16162086583) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G023082E2AtanH0 = N3.frac (90352721668910851278922833516956740955848381047030314769920752212256981013414195955885987477470281357458853448495807894807) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cb016e31a35a27b
  have hBridge7 : q11EdgeS002G023082E2AtanP6 = N3.frac (1301155184183338903470434364187810402213498706306321945205871480315171422952715080157598108864323822899611970212615225764692161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b38538e33fe66482
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-32324173167 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32324173166 rfl
  have hBridge11 : q11EdgeS002G023082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-32324173167 : Int) * (90352721668910851278922833516956740955848381047030314769920752212256981013414195955885987477470281357458853448495807894807 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (-2920577021335627597025285087832421325504804170360808665721436157375892994182231619974129752130542885694711805946453610065307188043769 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanH0) = N3.frac (-2920577021335627597025285087832421325504804170360808665721436157375892994182231619974129752130542885694711805946453610065307188043769) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G023082E2AtanDown) = N3.frac (32324173167) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32324173167) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32324173167 : Int) * (1301155184183338903470434364187810402213498706306321945205871480315171422952715080157598108864323822899611970212615225764692161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (42058765490682026192026217652714326751713052287576025503686875194854232812813360703826486921722120959770497382258620365558709406611443887 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G023082E2AtanDown) * q11EdgeS002G023082E2AtanP6) = N3.frac (42058765490682026192026217652714326751713052287576025503686875194854232812813360703826486921722120959770497382258620365558709406611443887) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (42058765490682026192026217652714326751713052287576025503686875194854232812813360703826486921722120959770497382258620365558709406611443887 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3235289653129386630155862896362640519362542483659694269514375014988787139447181592602037455517086227674653644789124643504516108200880299 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G023082E2AtanDown) * q11EdgeS002G023082E2AtanP6) / (13 : Rat)) = N3.frac (3235289653129386630155862896362640519362542483659694269514375014988787139447181592602037455517086227674653644789124643504516108200880299) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt33 : ((-2920577021335627597025285087832421325504804170360808665721436157375892994182231619974129752130542885694711805946453610065307188043769 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (3235289653129386630155862896362640519362542483659694269514375014988787139447181592602037455517086227674653644789124643504516108200880299 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((35 * 2 ^ 520 : Nat) : Int) : Int) = (-3530760969265825911015368441725789402350302463360899442107573121333076468107299740347219556408347776131845530762538904967586888219820476279551848927833427809 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanH0) - (((-q11EdgeS002G023082E2AtanDown) * q11EdgeS002G023082E2AtanP6) / (13 : Rat))) = N3.frac (-3530760969265825911015368441725789402350302463360899442107573121333076468107299740347219556408347776131845530762538904967586888219820476279551848927833427809) (((35 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt38 : ((-2920577021335627597025285087832421325504804170360808665721436157375892994182231619974129752130542885694711805946453610065307188043769 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (3235289653129386630155862896362640519362542483659694269514375014988787139447181592602037455517086227674653644789124643504516108200880299 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((35 * 2 ^ 520 : Nat) : Int) : Int) = (-3530760969265825910788898166006732338239392060615514605752195147476897869241293489298004456647045064649702908876342869030361133084581751234235721353771806879 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanH0) + (((-q11EdgeS002G023082E2AtanDown) * q11EdgeS002G023082E2AtanP6) / (13 : Rat))) = N3.frac (-3530760969265825910788898166006732338239392060615514605752195147476897869241293489298004456647045064649702908876342869030361133084581751234235721353771806879) (((35 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16162086583 : Int) * 1099511627776 - (-32324173167 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G023082E2AtanUp - q11EdgeS002G023082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt48 : ((-3530760969265825910788898166006732338239392060615514605752195147476897869241293489298004456647045064649702908876342869030361133084581751234235721353771806879 : Int) * 1099511627776 + (1 : Int) * ((35 * 2 ^ 520 : Nat) : Int)) * (((35 * 2 ^ 520 : Nat) : Int) : Int) = (-3530760969156564711527838437908376435196631239914313670758921157196827375654405478439312659942834351042480689885748926441111901283241072085460631368051650719 : Int) * ((35 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanH0) + (((-q11EdgeS002G023082E2AtanDown) * q11EdgeS002G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G023082E2AtanUp - q11EdgeS002G023082E2AtanDown)) = N3.frac (-3530760969156564711527838437908376435196631239914313670758921157196827375654405478439312659942834351042480689885748926441111901283241072085460631368051650719) (((35 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G023082E2AtanSeries.lo = N3.frac (-3530760969265825911015368441725789402350302463360899442107573121333076468107299740347219556408347776131845530762538904967586888219820476279551848927833427809) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ee0fdd42db145de
  have hBridge53 : q11EdgeS002G023082E2AtanSeries.hi = N3.frac (-3530760969156564711527838437908376435196631239914313670758921157196827375654405478439312659942834351042480689885748926441111901283241072085460631368051650719) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8cf7b6967535a3c
  have hInt54 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt55 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt56 : (-3530760969265825911015368441725789402350302463360899442107573121333076468107299740347219556408347776131845530762538904967586888219820476279551848927833427809 : Int) * ((35 * 2 ^ 520 : Nat) : Int) = (-3530760969265825911015368441725789402350302463360899442107573121333076468107299740347219556408347776131845530762538904967586888219820476279551848927833427809 : Int) * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanH0) - (((-q11EdgeS002G023082E2AtanDown) * q11EdgeS002G023082E2AtanP6) / (13 : Rat))) = q11EdgeS002G023082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt59 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt60 : (-3530760969156564711527838437908376435196631239914313670758921157196827375654405478439312659942834351042480689885748926441111901283241072085460631368051650719 : Int) * ((35 * 2 ^ 520 : Nat) : Int) = (-3530760969156564711527838437908376435196631239914313670758921157196827375654405478439312659942834351042480689885748926441111901283241072085460631368051650719 : Int) * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G023082E2AtanDown * q11EdgeS002G023082E2AtanH0) + (((-q11EdgeS002G023082E2AtanDown) * q11EdgeS002G023082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G023082E2AtanUp - q11EdgeS002G023082E2AtanDown)) = q11EdgeS002G023082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_991f54beefa26ba5 : q11EdgeS002G023082E2AtanShifted.lo = N3.frac (4975229444992749491437956078204463856874745079551739743311171751353731202509651692490548950905136475748914161094279491498396636224217296909229469775072203906137319777957999) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c090c91c8ddd3d3 : q11EdgeS002G023082E2AtanShifted.hi = N3.frac (995045889000633890284502530850657225971770886474436963719814670283578060744188360280863809006080937537201762932287551002746680920417386673901803156632193206549425272560413) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanShifted_exact : atanS q11EdgeS002G023082E2AtanReduced = q11EdgeS002G023082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082E2AtanReduced q11EdgeS002G023082E2AtanRatio q11EdgeS002G023082E2AtanIndex q11EdgeS002G023082E2AtanSeries q11EdgeS002G023082E2AtanShifted
    q11EdgeS002G023082E2AtanIndex_exact q11EdgeS002G023082E2AtanRatio_exact q11EdgeS002G023082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G023082E2AtanSeries.lo = N3.frac (-3530760969265825911015368441725789402350302463360899442107573121333076468107299740347219556408347776131845530762538904967586888219820476279551848927833427809) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ee0fdd42db145de
  have hBridge9 : q11EdgeS002G023082E2AtanSeries.hi = N3.frac (-3530760969156564711527838437908376435196631239914313670758921157196827375654405478439312659942834351042480689885748926441111901283241072085460631368051650719) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8cf7b6967535a3c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt12 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt13 : ((463647609000806116214 : Int) * ((35 * 2 ^ 520 : Nat) : Int) + (-3530760969265825911015368441725789402350302463360899442107573121333076468107299740347219556408347776131845530762538904967586888219820476279551848927833427809 : Int) * 1000000000000000000000) * (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) = (4975229444992749491437956078204463856874745079551739743311171751353731202509651692490548950905136475748914161094279491498396636224217296909229469775072203906137319777957999 : Int) * 1000000000000000000000 * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G023082E2AtanSeries.lo) = N3.frac (4975229444992749491437956078204463856874745079551739743311171751353731202509651692490548950905136475748914161094279491498396636224217296909229469775072203906137319777957999) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt17 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt18 : ((463647609000806116215 : Int) * ((35 * 2 ^ 520 : Nat) : Int) + (-3530760969156564711527838437908376435196631239914313670758921157196827375654405478439312659942834351042480689885748926441111901283241072085460631368051650719 : Int) * 1000000000000000000000) * (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) = (995045889000633890284502530850657225971770886474436963719814670283578060744188360280863809006080937537201762932287551002746680920417386673901803156632193206549425272560413 : Int) * 1000000000000000000000 * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G023082E2AtanSeries.hi) = N3.frac (995045889000633890284502530850657225971770886474436963719814670283578060744188360280863809006080937537201762932287551002746680920417386673901803156632193206549425272560413) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G023082E2AtanShifted.lo = N3.frac (4975229444992749491437956078204463856874745079551739743311171751353731202509651692490548950905136475748914161094279491498396636224217296909229469775072203906137319777957999) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_991f54beefa26ba5
  have hBridge21 : q11EdgeS002G023082E2AtanShifted.hi = N3.frac (995045889000633890284502530850657225971770886474436963719814670283578060744188360280863809006080937537201762932287551002746680920417386673901803156632193206549425272560413) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c090c91c8ddd3d3
  have hInt22 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt23 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt24 : (4975229444992749491437956078204463856874745079551739743311171751353731202509651692490548950905136475748914161094279491498396636224217296909229469775072203906137319777957999 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) = (4975229444992749491437956078204463856874745079551739743311171751353731202509651692490548950905136475748914161094279491498396636224217296909229469775072203906137319777957999 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G023082E2AtanSeries.lo) = q11EdgeS002G023082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt27 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt28 : (995045889000633890284502530850657225971770886474436963719814670283578060744188360280863809006080937537201762932287551002746680920417386673901803156632193206549425272560413 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) = (995045889000633890284502530850657225971770886474436963719814670283578060744188360280863809006080937537201762932287551002746680920417386673901803156632193206549425272560413 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G023082E2AtanSeries.hi) = q11EdgeS002G023082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G023082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3232bf0bceeac349 : q11EdgeS002G023082E2AtanPositive.lo = N3.frac (2604235071133087466354653433075589620481909426490897388710299133395150323744498765221639057769348332313097666127207879364033305942011843381592178502826228571769909573149923) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_295b08337dbe4bfc : q11EdgeS002G023082E2AtanPositive.hi = N3.frac (13021175355675857291815108077064952858118887304969415004003188502845664353749741533963647724409091678213040210818900983085643815060161154610901740511772899363892603683407761) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G023082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082E2AtanPositive_exact : atanP q11EdgeS002G023082E2AtanMagnitude = q11EdgeS002G023082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082E2AtanMagnitude q11EdgeS002G023082E2AtanReduced q11EdgeS002G023082E2AtanShifted q11EdgeS002G023082E2AtanPositive
    q11EdgeS002G023082E2AtanReduced_exact q11EdgeS002G023082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E2AtanMagnitude = N3.frac (1963964333498839448209) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (1 : Int) * 910855274550000000000 < (1963964333498839448209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1053109058948839448208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082E2AtanShifted.lo = N3.frac (4975229444992749491437956078204463856874745079551739743311171751353731202509651692490548950905136475748914161094279491498396636224217296909229469775072203906137319777957999) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_991f54beefa26ba5
  have hBridge24 : q11EdgeS002G023082E2AtanShifted.hi = N3.frac (995045889000633890284502530850657225971770886474436963719814670283578060744188360280863809006080937537201762932287551002746680920417386673901803156632193206549425272560413) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c090c91c8ddd3d3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt32 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt33 : ((157079632679489661923 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) - (995045889000633890284502530850657225971770886474436963719814670283578060744188360280863809006080937537201762932287551002746680920417386673901803156632193206549425272560413 : Int) * 100000000000000000000) * (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) = (2604235071133087466354653433075589620481909426490897388710299133395150323744498765221639057769348332313097666127207879364033305942011843381592178502826228571769909573149923 : Int) * 100000000000000000000 * ((667572021484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082E2AtanShifted.hi) = N3.frac (2604235071133087466354653433075589620481909426490897388710299133395150323744498765221639057769348332313097666127207879364033305942011843381592178502826228571769909573149923) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt42 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt43 : ((314159265358979323847 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) - (4975229444992749491437956078204463856874745079551739743311171751353731202509651692490548950905136475748914161094279491498396636224217296909229469775072203906137319777957999 : Int) * 200000000000000000000) * (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) = (13021175355675857291815108077064952858118887304969415004003188502845664353749741533963647724409091678213040210818900983085643815060161154610901740511772899363892603683407761 : Int) * 200000000000000000000 * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082E2AtanShifted.lo) = N3.frac (13021175355675857291815108077064952858118887304969415004003188502845664353749741533963647724409091678213040210818900983085643815060161154610901740511772899363892603683407761) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082E2AtanPositive.lo = N3.frac (2604235071133087466354653433075589620481909426490897388710299133395150323744498765221639057769348332313097666127207879364033305942011843381592178502826228571769909573149923) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3232bf0bceeac349
  have hBridge46 : q11EdgeS002G023082E2AtanPositive.hi = N3.frac (13021175355675857291815108077064952858118887304969415004003188502845664353749741533963647724409091678213040210818900983085643815060161154610901740511772899363892603683407761) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_295b08337dbe4bfc
  have hInt47 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt48 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt49 : (2604235071133087466354653433075589620481909426490897388710299133395150323744498765221639057769348332313097666127207879364033305942011843381592178502826228571769909573149923 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) = (2604235071133087466354653433075589620481909426490897388710299133395150323744498765221639057769348332313097666127207879364033305942011843381592178502826228571769909573149923 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082E2AtanShifted.hi) = q11EdgeS002G023082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt52 : (((3337860107421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt53 : (13021175355675857291815108077064952858118887304969415004003188502845664353749741533963647724409091678213040210818900983085643815060161154610901740511772899363892603683407761 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) = (13021175355675857291815108077064952858118887304969415004003188502845664353749741533963647724409091678213040210818900983085643815060161154610901740511772899363892603683407761 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082E2AtanShifted.lo) = q11EdgeS002G023082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082E2AtanValue_exact : atanI q11EdgeS002G023082E2AtanArgument = q11EdgeS002G023082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082E2AtanArgument q11EdgeS002G023082E2AtanMagnitude q11EdgeS002G023082E2AtanPositive q11EdgeS002G023082E2AtanValue
    q11EdgeS002G023082E2AtanMagnitude_exact q11EdgeS002G023082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E2AtanArgument = N3.frac (1963964333498839448209) (910855274550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (910855274550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910855274549999999999 rfl
  have hInt7 : (0 : Int) * 910855274550000000000 ≤ (1963964333498839448209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1963964333498839448209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082E2AtanPositive.lo = N3.frac (2604235071133087466354653433075589620481909426490897388710299133395150323744498765221639057769348332313097666127207879364033305942011843381592178502826228571769909573149923) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3232bf0bceeac349
  have hBridge10 : q11EdgeS002G023082E2AtanPositive.hi = N3.frac (13021175355675857291815108077064952858118887304969415004003188502845664353749741533963647724409091678213040210818900983085643815060161154610901740511772899363892603683407761) (((3337860107421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_295b08337dbe4bfc
  have hInt11 : 0 < ((667572021484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt12 : (1249637754489 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) ≤ (2604235071133087466354653433075589620481909426490897388710299133395150323744498765221639057769348332313097666127207879364033305942011843381592178502826228571769909573149923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1185969585289640824066037591131031790394581582839595986385333189379072259050758445510876944260048632474269699390351540895573703510154049437664968517568116110397181419061248 rfl
  have hInt13 : (2604235071133087466354653433075589620481909426490897388710299133395150323744498765221639057769348332313097666127207879364033305942011843381592178502826228571769909573149923 : Int) * 1099511627776 < ((1249637754489 : Int)+1) * ((667572021484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1105403840237658484943195196648287616157067849390549366252970768288221398432513742907412120368084277531350979498940508810878376071965725699665000794995083889602818580938751 rfl
  have hBridge14 : (rdn q11EdgeS002G023082E2AtanPositive.lo) = N3.frac (1249637754489) 1099511627776 := root129_rdn_cert (1249637754489 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((3337860107421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 3337860107421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3337860107421874)
  have hInt16 : ((1249637754491 : Int)-1) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) < (13021175355675857291815108077064952858118887304969415004003188502845664353749741533963647724409091678213040210818900983085643815060161154610901740511772899363892603683407761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5929848025777085451894485192588404528011868159826572950820498431440191985150840827566156142170044877610704354961672344789827690932409495630552900192751635590520659861569535 rfl
  have hInt17 : (13021175355675857291815108077064952858118887304969415004003188502845664353749741533963647724409091678213040210818900983085643815060161154610901740511772899363892603683407761 : Int) * 1099511627776 ≤ (1249637754491 : Int) * ((3337860107421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5527019101859411093151678746308192504746379001324153812371021356896276302265520114525289180970619672417399039484787903742432706978189380056096946370064364409479340138430464 rfl
  have hBridge18 : (rup q11EdgeS002G023082E2AtanPositive.hi) = N3.frac (1249637754491) 1099511627776 := root129_rup_cert (1249637754491 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082E2AtanValue.lo = N3.frac (1249637754489) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G023082E2AtanValue.hi = N3.frac (1249637754491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1249637754489 : Int) * 1099511627776 = (1249637754489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082E2AtanPositive.lo) = q11EdgeS002G023082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1249637754491 : Int) * 1099511627776 = (1249637754491 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082E2AtanPositive.hi) = q11EdgeS002G023082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082E2 : EV := ⟨⟨((-282446262181 : Rat) / 549755813888), ((-564892524345 : Rat) / 1099511627776)⟩, ⟨((-1854589908817 : Rat) / 2199023255552), ((-927294954367 : Rat) / 1099511627776)⟩, ⟨((1249637754489 : Rat) / 1099511627776), ((1249637754491 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G023082E2AtU_exact : edge q11EdgeS002G023082E2U q11EdgeS002G023082Y = q11EdgeS002G023082E2 := by
  refine q11Edge082_exact q11EdgeS002G023082E2U q11EdgeS002G023082Y q11EdgeS002G023082E2LogArgument q11EdgeS002G023082E2AtanArgument q11EdgeS002G023082E2LogValue q11EdgeS002G023082E2AtanValue q11EdgeS002G023082E2
    q11EdgeS002G023082E2LogArgument_exact q11EdgeS002G023082E2AtanArgument_exact q11EdgeS002G023082E2LogValue_exact q11EdgeS002G023082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082E2U = N3.frac (1963964333498839448209) (5031641552646805205000) := rfl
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
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (1963964333498839448209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1963964333498839448209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082E2LogValue.lo = N3.frac (-1854589908817) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G023082E2LogValue.hi = N3.frac (-927294954367) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1854589908817 : Int) * (2199023255552 : Int) = (-1854589908817 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.lo) = N3.frac (-1854589908817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-927294954367 : Int) * (1099511627776 : Int) = (-927294954367 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.hi) = N3.frac (-927294954367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082E2AtanValue.lo = N3.frac (1249637754489) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G023082E2AtanValue.hi = N3.frac (1249637754491) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1854589908817 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4053613164369 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4053613164369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1963964333498839448209 : Int) * (-4053613164369 : Int) * (11064696787872097584311078748160000 : Int) = (-7961151676622084605043570379665121 : Int) * 5031641552646805205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.lo) - (1 : Rat))) = N3.frac (-7961151676622084605043570379665121) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (1249637754489 : Int) * (8644294365525076237743030272 : Int) = (1778498656176755609304609375 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082E2AtanValue.lo) = N3.frac (1778498656176755609304609375) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7961151676622084605043570379665121 : Int) * 8644294365525076237743030272 + (1778498656176755609304609375 : Int) * 11064696787872097584311078748160000) * (11064696787872097584311078748160000 : Int) = (-5684673396715837425133670379665121 : Int) * 11064696787872097584311078748160000 * 8644294365525076237743030272 := rfl
  have hBridge57 : ((q11EdgeS002G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E2AtanValue.lo)) = N3.frac (-5684673396715837425133670379665121) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-927294954367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2026806582143 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2026806582143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1963964333498839448209 : Int) * (-2026806582143 : Int) * (5532348393936048792155539374080000 : Int) = (-3980575838229537782681583352731887 : Int) * 5031641552646805205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.hi) - (1 : Rat))) = N3.frac (-3980575838229537782681583352731887) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (1249637754491 : Int) * (8644294365525076237743030272 : Int) = (1778498656179602032037578125 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082E2AtanValue.hi) = N3.frac (1778498656179602032037578125) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5532348393936048792155539374080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3980575838229537782681583352731887 : Int) * 8644294365525076237743030272 + (1778498656179602032037578125 : Int) * 5532348393936048792155539374080000) * (5532348393936048792155539374080000 : Int) = (-2842336698274592482177533352731887 : Int) * 5532348393936048792155539374080000 * 8644294365525076237743030272 := rfl
  have hBridge77 : ((q11EdgeS002G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E2AtanValue.hi)) = N3.frac (-2842336698274592482177533352731887) (5532348393936048792155539374080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11064696787872097584311078748160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-564892524362 : Int) * 11064696787872097584311078748160000 ≤ (-5684673396715837425133670379665121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3228610957784947200440142191919104 rfl
  have hInt80 : (-5684673396715837425133670379665121 : Int) * 1099511627776 < ((-564892524362 : Int)+1) * 11064696787872097584311078748160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7836085830087150383870936556240895 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E2AtanValue.lo))) = N3.frac (-564892524362) 1099511627776 := root129_rdn_cert (-564892524362 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5532348393936048792155539374080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-564892524345 : Int)-1) * 5532348393936048792155539374080000 < (-2842336698274592482177533352731887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4714890387694954012480149481586687 rfl
  have hInt84 : (-2842336698274592482177533352731887 : Int) * 1099511627776 ≤ (-564892524345 : Int) * 5532348393936048792155539374080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 817458006241094779675389892493312 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E2AtanValue.hi))) = N3.frac (-564892524345) 1099511627776 := root129_rup_cert (-564892524345 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082E2.g.lo = N3.frac (-282446262181) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-564892524362 : Int) * 549755813888 = (-282446262181 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E2AtanValue.lo))) = q11EdgeS002G023082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082E2.g.hi = N3.frac (-564892524345) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-564892524345 : Int) * 1099511627776 = (-564892524345 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082E2AtanValue.hi))) = q11EdgeS002G023082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082E2.l.lo = N3.frac (-1854589908817) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1854589908817 : Int) * 2199023255552 = (-1854589908817 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.lo) = q11EdgeS002G023082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082E2.l.hi = N3.frac (-927294954367) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-927294954367 : Int) * 1099511627776 = (-927294954367 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082E2LogValue.hi) = q11EdgeS002G023082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082E2.a.lo = N3.frac (1249637754489) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1249637754489 : Int) * 1099511627776 = (1249637754489 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G023082E2AtanValue.lo = q11EdgeS002G023082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082E2.a.hi = N3.frac (1249637754491) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1249637754491 : Int) * 1099511627776 = (1249637754491 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G023082E2AtanValue.hi = q11EdgeS002G023082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082E2_exact : edge (q11EdgeS002G023082X - 2) q11EdgeS002G023082Y = q11EdgeS002G023082E2 := by
  rw [q11EdgeS002G023082E2U_exact]
  exact q11EdgeS002G023082E2AtU_exact

end Li2Lean.P0.Q11Data
end
