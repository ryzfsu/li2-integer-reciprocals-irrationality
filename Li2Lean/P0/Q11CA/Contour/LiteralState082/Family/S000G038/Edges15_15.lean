/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G038.Coordinates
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
def q11EdgeS000G038082E2U : Rat := ((126413750209905903209 : Rat) / 312772648958280205000)
def q11EdgeS000G038082E2LogArgument : Rat := ((16427248242794116987790185701986076497681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082E2AtanArgument : Rat := ((126413750209905903209 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082E2U_exact : q11EdgeS000G038082X - 2 = q11EdgeS000G038082E2U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 1 - (2 : Int) * 312772648958280205000) * (312772648958280205000 : Int) = (126413750209905903209 : Int) * 312772648958280205000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082X - (2 : Rat)) = N3.frac (126413750209905903209) (312772648958280205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082E2U = N3.frac (126413750209905903209) (312772648958280205000) := rfl
  have hInt9 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126413750209905903209 : Int) * 312772648958280205000 = (126413750209905903209 : Int) * 312772648958280205000 := rfl
  have hBridge12 : (q11EdgeS000G038082X - (2 : Rat)) = q11EdgeS000G038082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082E2LogArgument_exact : q11EdgeS000G038082E2U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082E2LogArgument := by
  have hBridge1 : q11EdgeS000G038082E2U = N3.frac (126413750209905903209) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126413750209905903209 : Int) * (126413750209905903209 : Int) * (97826729936379579405966631294842025000000 : Int) = (15980436242132484787633935701986076497681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082E2U * q11EdgeS000G038082E2U) = N3.frac (15980436242132484787633935701986076497681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2U ^ 2) = (q11EdgeS000G038082E2U * q11EdgeS000G038082E2U) := pow_two q11EdgeS000G038082E2U
  have hBridge8 : (q11EdgeS000G038082E2U ^ 2) = N3.frac (15980436242132484787633935701986076497681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt10 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4227585602500000 : Int) * (4227585602500000 : Int) * (3913069197455183176238665251793681 : Int) = (17872480026465288006250000000000 : Int) * 62554529791656041 * 62554529791656041 := rfl
  have hBridge14 : (q11EdgeS000G038082Y * q11EdgeS000G038082Y) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G038082Y ^ 2) = (q11EdgeS000G038082Y * q11EdgeS000G038082Y) := pow_two q11EdgeS000G038082Y
  have hBridge16 : (q11EdgeS000G038082Y ^ 2) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := hBridge15.trans hBridge14
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15980436242132484787633935701986076497681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (16427248242794116987790185701986076497681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082E2U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (16427248242794116987790185701986076497681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082E2LogArgument = N3.frac (16427248242794116987790185701986076497681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16427248242794116987790185701986076497681 : Int) * 97826729936379579405966631294842025000000 = (16427248242794116987790185701986076497681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082E2U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082E2AtanArgument_exact : q11EdgeS000G038082E2U / q11EdgeS000G038082Y = q11EdgeS000G038082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G038082E2U = N3.frac (126413750209905903209) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126413750209905903209 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (126413750209905903209 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082E2U / q11EdgeS000G038082Y) = N3.frac (126413750209905903209) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082E2AtanArgument = N3.frac (126413750209905903209) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (126413750209905903209 : Int) * 21137928012500000000 = (126413750209905903209 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082E2U / q11EdgeS000G038082Y) = q11EdgeS000G038082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082E2LogK : Int := -2
def q11EdgeS000G038082E2LogDown : Rat := ((184632057793 : Rat) / 274877906944)
def q11EdgeS000G038082E2LogUp : Rat := ((738528231173 : Rat) / 1099511627776)
def q11EdgeS000G038082E2LogY : Rat := ((-90245849151 : Rat) / 459509964737)
theorem q11EdgeS000G038082E2LogK_exact : logRed q11EdgeS000G038082E2LogArgument = q11EdgeS000G038082E2LogK := by
  have hBridge1 : q11EdgeS000G038082E2LogArgument = N3.frac (16427248242794116987790185701986076497681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (41979890671379006901631032817017333012721 : Int) * 16427248242794116987790185701986076497681 + (-7049342094053251540791896661859016199676 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082E2LogArgument.num = (16427248242794116987790185701986076497681 : Int) ∧ q11EdgeS000G038082E2LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (41979890671379006901631032817017333012721) (-7049342094053251540791896661859016199676) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16427248242794116987790185701986076497681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16427248242794116987790185701986076497681 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16427248242794116987790185701986076497681 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97826729936379579405966631294842025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97826729936379579405966631294842025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97826729936379579405966631294842025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12228341242047447425745828911855253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16427248242794116987790185701986076497681 : Int) * 8 * (12228341242047447425745828911855253125000 : Int) = (16427248242794116987790185701986076497681 : Int) * 97826729936379579405966631294842025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G038082E2LogArgument / pow2z (-3 : Int)) = N3.frac (16427248242794116987790185701986076497681) (12228341242047447425745828911855253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (12228341242047447425745828911855253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12228341242047447425745828911855253124999 rfl
  have hInt42 : (4 : Int) * 12228341242047447425745828911855253125000 < (16427248242794116987790185701986076497681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368379760192561260387241458537216993042 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G038082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G038082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16427248242794116987790185701986076497681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS000G038082E2LogArgument (-3) he hBridge43
theorem q11EdgeS000G038082E2LogDown_exact : rdn (q11EdgeS000G038082E2LogArgument / pow2z q11EdgeS000G038082E2LogK) = q11EdgeS000G038082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G038082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G038082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G038082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G038082E2LogArgument = N3.frac (16427248242794116987790185701986076497681) (97826729936379579405966631294842025000000) := rfl
  have hInt11 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16427248242794116987790185701986076497681 : Int) * 4 * (24456682484094894851491657823710506250000 : Int) = (16427248242794116987790185701986076497681 : Int) * 97826729936379579405966631294842025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082E2LogArgument / pow2z q11EdgeS000G038082E2LogK) = N3.frac (16427248242794116987790185701986076497681) (24456682484094894851491657823710506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24456682484094894851491657823710506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (738528231172 : Int) * 24456682484094894851491657823710506250000 ≤ (16427248242794116987790185701986076497681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1157513614297320089237023447742574187456 rfl
  have hInt19 : (16427248242794116987790185701986076497681 : Int) * 1099511627776 < ((738528231172 : Int)+1) * 24456682484094894851491657823710506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23299168869797574762254634375967932062543 rfl
  have hBridge20 : (rdn (q11EdgeS000G038082E2LogArgument / pow2z q11EdgeS000G038082E2LogK)) = N3.frac (738528231172) 1099511627776 := root129_rdn_cert (738528231172 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G038082E2LogDown = N3.frac (184632057793) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (738528231172 : Int) * 274877906944 = (184632057793 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G038082E2LogArgument / pow2z q11EdgeS000G038082E2LogK)) = q11EdgeS000G038082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G038082E2LogUp_exact : rup (q11EdgeS000G038082E2LogArgument / pow2z q11EdgeS000G038082E2LogK) = q11EdgeS000G038082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS000G038082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G038082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G038082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G038082E2LogArgument = N3.frac (16427248242794116987790185701986076497681) (97826729936379579405966631294842025000000) := rfl
  have hInt18 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16427248242794116987790185701986076497681 : Int) * 4 * (24456682484094894851491657823710506250000 : Int) = (16427248242794116987790185701986076497681 : Int) * 97826729936379579405966631294842025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G038082E2LogArgument / pow2z q11EdgeS000G038082E2LogK) = N3.frac (16427248242794116987790185701986076497681) (24456682484094894851491657823710506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24456682484094894851491657823710506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((738528231173 : Int)-1) * 24456682484094894851491657823710506250000 < (16427248242794116987790185701986076497681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157513614297320089237023447742574187455 rfl
  have hInt26 : (16427248242794116987790185701986076497681 : Int) * 1099511627776 ≤ (738528231173 : Int) * 24456682484094894851491657823710506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23299168869797574762254634375967932062544 rfl
  have hBridge27 : (rup (q11EdgeS000G038082E2LogArgument / pow2z q11EdgeS000G038082E2LogK)) = N3.frac (738528231173) 1099511627776 := root129_rup_cert (738528231173 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G038082E2LogUp = N3.frac (738528231173) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (738528231173 : Int) * 1099511627776 = (738528231173 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G038082E2LogArgument / pow2z q11EdgeS000G038082E2LogK)) = q11EdgeS000G038082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G038082E2LogY_exact : logCoordinate q11EdgeS000G038082E2LogDown = q11EdgeS000G038082E2LogY := by
  have hBridge1 : q11EdgeS000G038082E2LogDown = N3.frac (184632057793) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((184632057793 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-90245849151 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082E2LogDown - (1 : Rat)) = N3.frac (-90245849151) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((184632057793 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (459509964737 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082E2LogDown + (1 : Rat)) = N3.frac (459509964737) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-90245849151 : Int) * 274877906944 * (459509964737 : Int) = (-90245849151 : Int) * 274877906944 * (459509964737 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082E2LogDown - (1 : Rat)) / (q11EdgeS000G038082E2LogDown + (1 : Rat))) = N3.frac (-90245849151) (459509964737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082E2LogDown = ((q11EdgeS000G038082E2LogDown - (1 : Rat)) / (q11EdgeS000G038082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082E2LogDown = N3.frac (-90245849151) (459509964737) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt23 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-90245849151 : Int) * 459509964737 = (-90245849151 : Int) * 459509964737 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082E2LogDown = q11EdgeS000G038082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082E2LogH0 : Rat := ((163715363120177088336368099483516111538998359095938019050996395550293541030685514210674413017907103563138836999149826828 : Rat) / 161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865)
def q11EdgeS000G038082E2LogH1 : Rat := ((783493471606249609474887794592164665530663059144665493880155858592373153975770868362236914838689 : Rat) / 2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755)
def q11EdgeS000G038082E2LogH2 : Rat := ((745459234173999806760027949058490600304199635389146381127080012859855968 : Rat) / 3624351682191499356374311829338593880345734337157615179313812033848766465)
def q11EdgeS000G038082E2LogH3 : Rat := ((505601810862208243835300676311734019774774292535 : Rat) / 3432973572408024166102505102789704431788983653197)
def q11EdgeS000G038082E2LogH4 : Rat := ((2395942304219454245058068 : Rat) / 20903791361567299364437731)
def q11EdgeS000G038082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082E2LogP1 : Rat := ((8144313288985047420801 : Rat) / 211149407692598983479169)
def q11EdgeS000G038082E2LogP2 : Rat := ((66329838949138440542049742228602702367481601 : Rat) / 44584072368935378780552014321944213399856930561)
def q11EdgeS000G038082E2LogP3 : Rat := ((540210988809706194237208171466413113532321447817040495558872182401 : Rat) / 9413900473224673652920290465814529559339569706902896569646265022983809)
def q11EdgeS000G038082E2LogP4 : Rat := ((4399647535018642902317362494524046205128649784427498733536457553309261982814531073523201 : Rat) / 1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721)
def q11EdgeS000G038082E2LogP5 : Rat := ((35832107886302640173873772875643979655147119389247741656686054765714372214499116540060167901313186845083504001 : Rat) / 419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849)
def q11EdgeS000G038082E2LogP6 : Rat := ((291827912430760511012828386325192361218708317107998814077122676163235853503074317775621863242055447656583942907624773251656614124801 : Rat) / 88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481)
theorem q11EdgeS000G038082E2LogH6_exact : hsum (q11EdgeS000G038082E2LogY ^ 2) 6 0 = q11EdgeS000G038082E2LogH6 := by
  have hBridge1 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt2 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge6 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge8 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082E2LogH5_exact : hsum (q11EdgeS000G038082E2LogY ^ 2) 5 1 = q11EdgeS000G038082E2LogH5 := by
  have hBridge1 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt2 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge6 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge8 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8144313288985047420801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 211149407692598983479169 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH6)) = q11EdgeS000G038082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 5 0 q11EdgeS000G038082E2LogH6 q11EdgeS000G038082E2LogH5 q11EdgeS000G038082E2LogH6_exact hBridge32
theorem q11EdgeS000G038082E2LogH4_exact : hsum (q11EdgeS000G038082E2LogY ^ 2) 4 2 = q11EdgeS000G038082E2LogH4 := by
  have hBridge1 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt2 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge6 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge8 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E2LogH4 = N3.frac (2395942304219454245058068) (20903791361567299364437731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2322643484618588818270859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8144313288985047420801 : Int) * (1 : Int) * (2322643484618588818270859 : Int) = (8144313288985047420801 : Int) * 211149407692598983479169 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH5) = N3.frac (8144313288985047420801) (2322643484618588818270859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2322643484618588818270859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20903791361567299364437731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2322643484618588818270859 + (8144313288985047420801 : Int) * 9) * (20903791361567299364437731 : Int) = (2395942304219454245058068 : Int) * 9 * 2322643484618588818270859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH5)) = N3.frac (2395942304219454245058068) (20903791361567299364437731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20903791361567299364437731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20903791361567299364437731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2395942304219454245058068 : Int) * 20903791361567299364437731 = (2395942304219454245058068 : Int) * 20903791361567299364437731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH5)) = q11EdgeS000G038082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 4 1 q11EdgeS000G038082E2LogH5 q11EdgeS000G038082E2LogH4 q11EdgeS000G038082E2LogH5_exact hBridge32
theorem q11EdgeS000G038082E2LogH3_exact : hsum (q11EdgeS000G038082E2LogY ^ 2) 3 3 = q11EdgeS000G038082E2LogH3 := by
  have hBridge1 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt2 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge6 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge8 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E2LogH3 = N3.frac (505601810862208243835300676311734019774774292535) (3432973572408024166102505102789704431788983653197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E2LogH4 = N3.frac (2395942304219454245058068) (20903791361567299364437731) := rfl
  have hInt19 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20903791361567299364437731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (490424796058289166586072157541386347398426236171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8144313288985047420801 : Int) * (2395942304219454245058068 : Int) * (490424796058289166586072157541386347398426236171 : Int) = (2168144971988439607032645538621096053764008052 : Int) * 211149407692598983479169 * 20903791361567299364437731 := rfl
  have hBridge23 : ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH4) = N3.frac (2168144971988439607032645538621096053764008052) (490424796058289166586072157541386347398426236171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (490424796058289166586072157541386347398426236171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3432973572408024166102505102789704431788983653197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 490424796058289166586072157541386347398426236171 + (2168144971988439607032645538621096053764008052 : Int) * 7) * (3432973572408024166102505102789704431788983653197 : Int) = (505601810862208243835300676311734019774774292535 : Int) * 7 * 490424796058289166586072157541386347398426236171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH4)) = N3.frac (505601810862208243835300676311734019774774292535) (3432973572408024166102505102789704431788983653197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3432973572408024166102505102789704431788983653197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3432973572408024166102505102789704431788983653197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (505601810862208243835300676311734019774774292535 : Int) * 3432973572408024166102505102789704431788983653197 = (505601810862208243835300676311734019774774292535 : Int) * 3432973572408024166102505102789704431788983653197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH4)) = q11EdgeS000G038082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 3 2 q11EdgeS000G038082E2LogH4 q11EdgeS000G038082E2LogH3 q11EdgeS000G038082E2LogH4_exact hBridge32
theorem q11EdgeS000G038082E2LogH2_exact : hsum (q11EdgeS000G038082E2LogY ^ 2) 2 4 = q11EdgeS000G038082E2LogH2 := by
  have hBridge1 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt2 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge6 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge8 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E2LogH2 = N3.frac (745459234173999806760027949058490600304199635389146381127080012859855968) (3624351682191499356374311829338593880345734337157615179313812033848766465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E2LogH3 = N3.frac (505601810862208243835300676311734019774774292535) (3432973572408024166102505102789704431788983653197) := rfl
  have hInt19 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3432973572408024166102505102789704431788983653197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (724870336438299871274862365867718776069146867431523035862762406769753293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8144313288985047420801 : Int) * (505601810862208243835300676311734019774774292535 : Int) * (724870336438299871274862365867718776069146867431523035862762406769753293 : Int) = (4117779547139987097033116638154364847010553591524669052863521218020535 : Int) * 211149407692598983479169 * 3432973572408024166102505102789704431788983653197 := rfl
  have hBridge23 : ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH3) = N3.frac (4117779547139987097033116638154364847010553591524669052863521218020535) (724870336438299871274862365867718776069146867431523035862762406769753293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (724870336438299871274862365867718776069146867431523035862762406769753293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3624351682191499356374311829338593880345734337157615179313812033848766465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 724870336438299871274862365867718776069146867431523035862762406769753293 + (4117779547139987097033116638154364847010553591524669052863521218020535 : Int) * 5) * (3624351682191499356374311829338593880345734337157615179313812033848766465 : Int) = (745459234173999806760027949058490600304199635389146381127080012859855968 : Int) * 5 * 724870336438299871274862365867718776069146867431523035862762406769753293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH3)) = N3.frac (745459234173999806760027949058490600304199635389146381127080012859855968) (3624351682191499356374311829338593880345734337157615179313812033848766465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3624351682191499356374311829338593880345734337157615179313812033848766465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3624351682191499356374311829338593880345734337157615179313812033848766465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (745459234173999806760027949058490600304199635389146381127080012859855968 : Int) * 3624351682191499356374311829338593880345734337157615179313812033848766465 = (745459234173999806760027949058490600304199635389146381127080012859855968 : Int) * 3624351682191499356374311829338593880345734337157615179313812033848766465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH3)) = q11EdgeS000G038082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 2 3 q11EdgeS000G038082E2LogH3 q11EdgeS000G038082E2LogH2 q11EdgeS000G038082E2LogH3_exact hBridge32
theorem q11EdgeS000G038082E2LogH1_exact : hsum (q11EdgeS000G038082E2LogY ^ 2) 1 5 = q11EdgeS000G038082E2LogH1 := by
  have hBridge1 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt2 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge6 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge8 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E2LogH1 = N3.frac (783493471606249609474887794592164665530663059144665493880155858592373153975770868362236914838689) (2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E2LogH2 = N3.frac (745459234173999806760027949058490600304199635389146381127080012859855968) (3624351682191499356374311829338593880345734337157615179313812033848766465) := rfl
  have hInt19 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3624351682191499356374311829338593880345734337157615179313812033848766465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (765279710964409840396166249471950795468133069400192492001238638356217127119673482910784673267585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8144313288985047420801 : Int) * (745459234173999806760027949058490600304199635389146381127080012859855968 : Int) * (765279710964409840396166249471950795468133069400192492001238638356217127119673482910784673267585 : Int) = (6071253547279923026240515040071290020843329914824333959639073412052008952032461817150747190368 : Int) * 211149407692598983479169 * 3624351682191499356374311829338593880345734337157615179313812033848766465 := rfl
  have hBridge23 : ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH2) = N3.frac (6071253547279923026240515040071290020843329914824333959639073412052008952032461817150747190368) (765279710964409840396166249471950795468133069400192492001238638356217127119673482910784673267585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (765279710964409840396166249471950795468133069400192492001238638356217127119673482910784673267585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 765279710964409840396166249471950795468133069400192492001238638356217127119673482910784673267585 + (6071253547279923026240515040071290020843329914824333959639073412052008952032461817150747190368 : Int) * 3) * (2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755 : Int) = (783493471606249609474887794592164665530663059144665493880155858592373153975770868362236914838689 : Int) * 3 * 765279710964409840396166249471950795468133069400192492001238638356217127119673482910784673267585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH2)) = N3.frac (783493471606249609474887794592164665530663059144665493880155858592373153975770868362236914838689) (2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (783493471606249609474887794592164665530663059144665493880155858592373153975770868362236914838689 : Int) * 2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755 = (783493471606249609474887794592164665530663059144665493880155858592373153975770868362236914838689 : Int) * 2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH2)) = q11EdgeS000G038082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 1 4 q11EdgeS000G038082E2LogH2 q11EdgeS000G038082E2LogH1 q11EdgeS000G038082E2LogH2_exact hBridge32
theorem q11EdgeS000G038082E2LogH0_exact : hsum (q11EdgeS000G038082E2LogY ^ 2) 0 6 = q11EdgeS000G038082E2LogH0 := by
  have hBridge1 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt2 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge6 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge8 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E2LogH0 = N3.frac (163715363120177088336368099483516111538998359095938019050996395550293541030685514210674413017907103563138836999149826828) (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E2LogH1 = N3.frac (783493471606249609474887794592164665530663059144665493880155858592373153975770868362236914838689) (2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755) := rfl
  have hInt19 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8144313288985047420801 : Int) * (783493471606249609474887794592164665530663059144665493880155858592373153975770868362236914838689 : Int) * (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 : Int) = (2127005430878602540570432357417277646735780534502365190171019100176488010560549187659817211883610921049398028139389963 : Int) * 211149407692598983479169 * 2295839132893229521188498748415852386404399208200577476003715915068651381359020448732354019802755 := rfl
  have hBridge23 : ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH1) = N3.frac (2127005430878602540570432357417277646735780534502365190171019100176488010560549187659817211883610921049398028139389963) (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 + (2127005430878602540570432357417277646735780534502365190171019100176488010560549187659817211883610921049398028139389963 : Int) * 1) * (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 : Int) = (163715363120177088336368099483516111538998359095938019050996395550293541030685514210674413017907103563138836999149826828 : Int) * 1 * 161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH1)) = N3.frac (163715363120177088336368099483516111538998359095938019050996395550293541030685514210674413017907103563138836999149826828) (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163715363120177088336368099483516111538998359095938019050996395550293541030685514210674413017907103563138836999149826828 : Int) * 161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 = (163715363120177088336368099483516111538998359095938019050996395550293541030685514210674413017907103563138836999149826828 : Int) * 161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082E2LogY ^ 2) * q11EdgeS000G038082E2LogH1)) = q11EdgeS000G038082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 0 5 q11EdgeS000G038082E2LogH1 q11EdgeS000G038082E2LogH0 q11EdgeS000G038082E2LogH1_exact hBridge32
theorem q11EdgeS000G038082E2LogP0_exact : (q11EdgeS000G038082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082E2LogP0 := by
  have hBridge1 : q11EdgeS000G038082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082E2LogP1_exact : (q11EdgeS000G038082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082E2LogP1 := by
  have hBridge1 : q11EdgeS000G038082E2LogP1 = N3.frac (8144313288985047420801) (211149407692598983479169) := rfl
  have hBridge2 : q11EdgeS000G038082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt4 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge8 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge10 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8144313288985047420801 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 1 * 211149407692598983479169 := rfl
  have hBridge15 : (q11EdgeS000G038082E2LogP0 * (q11EdgeS000G038082E2LogY ^ 2)) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8144313288985047420801 : Int) * 211149407692598983479169 = (8144313288985047420801 : Int) * 211149407692598983479169 := rfl
  have hBridge19 : (q11EdgeS000G038082E2LogP0 * (q11EdgeS000G038082E2LogY ^ 2)) = q11EdgeS000G038082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 0 q11EdgeS000G038082E2LogP0 q11EdgeS000G038082E2LogP1 q11EdgeS000G038082E2LogP0_exact hBridge19
theorem q11EdgeS000G038082E2LogP2_exact : (q11EdgeS000G038082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082E2LogP2 := by
  have hBridge1 : q11EdgeS000G038082E2LogP2 = N3.frac (66329838949138440542049742228602702367481601) (44584072368935378780552014321944213399856930561) := rfl
  have hBridge2 : q11EdgeS000G038082E2LogP1 = N3.frac (8144313288985047420801) (211149407692598983479169) := rfl
  have hBridge3 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt4 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge8 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge10 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge9.trans hBridge8
  have hInt11 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44584072368935378780552014321944213399856930561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8144313288985047420801 : Int) * (8144313288985047420801 : Int) * (44584072368935378780552014321944213399856930561 : Int) = (66329838949138440542049742228602702367481601 : Int) * 211149407692598983479169 * 211149407692598983479169 := rfl
  have hBridge15 : (q11EdgeS000G038082E2LogP1 * (q11EdgeS000G038082E2LogY ^ 2)) = N3.frac (66329838949138440542049742228602702367481601) (44584072368935378780552014321944213399856930561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44584072368935378780552014321944213399856930561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44584072368935378780552014321944213399856930561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66329838949138440542049742228602702367481601 : Int) * 44584072368935378780552014321944213399856930561 = (66329838949138440542049742228602702367481601 : Int) * 44584072368935378780552014321944213399856930561 := rfl
  have hBridge19 : (q11EdgeS000G038082E2LogP1 * (q11EdgeS000G038082E2LogY ^ 2)) = q11EdgeS000G038082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 1 q11EdgeS000G038082E2LogP1 q11EdgeS000G038082E2LogP2 q11EdgeS000G038082E2LogP1_exact hBridge19
theorem q11EdgeS000G038082E2LogP3_exact : (q11EdgeS000G038082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082E2LogP3 := by
  have hBridge1 : q11EdgeS000G038082E2LogP3 = N3.frac (540210988809706194237208171466413113532321447817040495558872182401) (9413900473224673652920290465814529559339569706902896569646265022983809) := rfl
  have hBridge2 : q11EdgeS000G038082E2LogP2 = N3.frac (66329838949138440542049742228602702367481601) (44584072368935378780552014321944213399856930561) := rfl
  have hBridge3 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt4 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge8 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge10 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge9.trans hBridge8
  have hInt11 : (44584072368935378780552014321944213399856930561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9413900473224673652920290465814529559339569706902896569646265022983809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66329838949138440542049742228602702367481601 : Int) * (8144313288985047420801 : Int) * (9413900473224673652920290465814529559339569706902896569646265022983809 : Int) = (540210988809706194237208171466413113532321447817040495558872182401 : Int) * 44584072368935378780552014321944213399856930561 * 211149407692598983479169 := rfl
  have hBridge15 : (q11EdgeS000G038082E2LogP2 * (q11EdgeS000G038082E2LogY ^ 2)) = N3.frac (540210988809706194237208171466413113532321447817040495558872182401) (9413900473224673652920290465814529559339569706902896569646265022983809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9413900473224673652920290465814529559339569706902896569646265022983809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9413900473224673652920290465814529559339569706902896569646265022983809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (540210988809706194237208171466413113532321447817040495558872182401 : Int) * 9413900473224673652920290465814529559339569706902896569646265022983809 = (540210988809706194237208171466413113532321447817040495558872182401 : Int) * 9413900473224673652920290465814529559339569706902896569646265022983809 := rfl
  have hBridge19 : (q11EdgeS000G038082E2LogP2 * (q11EdgeS000G038082E2LogY ^ 2)) = q11EdgeS000G038082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 2 q11EdgeS000G038082E2LogP2 q11EdgeS000G038082E2LogP3 q11EdgeS000G038082E2LogP2_exact hBridge19
theorem q11EdgeS000G038082E2LogP4_exact : (q11EdgeS000G038082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082E2LogP4 := by
  have hBridge1 : q11EdgeS000G038082E2LogP4 = N3.frac (4399647535018642902317362494524046205128649784427498733536457553309261982814531073523201) (1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721) := rfl
  have hBridge2 : q11EdgeS000G038082E2LogP3 = N3.frac (540210988809706194237208171466413113532321447817040495558872182401) (9413900473224673652920290465814529559339569706902896569646265022983809) := rfl
  have hBridge3 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt4 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge8 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge10 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge9.trans hBridge8
  have hInt11 : (9413900473224673652920290465814529559339569706902896569646265022983809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (540210988809706194237208171466413113532321447817040495558872182401 : Int) * (8144313288985047420801 : Int) * (1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721 : Int) = (4399647535018642902317362494524046205128649784427498733536457553309261982814531073523201 : Int) * 9413900473224673652920290465814529559339569706902896569646265022983809 * 211149407692598983479169 := rfl
  have hBridge15 : (q11EdgeS000G038082E2LogP3 * (q11EdgeS000G038082E2LogY ^ 2)) = N3.frac (4399647535018642902317362494524046205128649784427498733536457553309261982814531073523201) (1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4399647535018642902317362494524046205128649784427498733536457553309261982814531073523201 : Int) * 1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721 = (4399647535018642902317362494524046205128649784427498733536457553309261982814531073523201 : Int) * 1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721 := rfl
  have hBridge19 : (q11EdgeS000G038082E2LogP3 * (q11EdgeS000G038082E2LogY ^ 2)) = q11EdgeS000G038082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 3 q11EdgeS000G038082E2LogP3 q11EdgeS000G038082E2LogP4 q11EdgeS000G038082E2LogP3_exact hBridge19
theorem q11EdgeS000G038082E2LogP5_exact : (q11EdgeS000G038082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082E2LogP5 := by
  have hBridge1 : q11EdgeS000G038082E2LogP5 = N3.frac (35832107886302640173873772875643979655147119389247741656686054765714372214499116540060167901313186845083504001) (419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849) := rfl
  have hBridge2 : q11EdgeS000G038082E2LogP4 = N3.frac (4399647535018642902317362494524046205128649784427498733536457553309261982814531073523201) (1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721) := rfl
  have hBridge3 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt4 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge8 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge10 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge9.trans hBridge8
  have hInt11 : (1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4399647535018642902317362494524046205128649784427498733536457553309261982814531073523201 : Int) * (8144313288985047420801 : Int) * (419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849 : Int) = (35832107886302640173873772875643979655147119389247741656686054765714372214499116540060167901313186845083504001 : Int) * 1987739508998467117912120128498573494722423556883616862340879580146018511999151903664375774721 * 211149407692598983479169 := rfl
  have hBridge15 : (q11EdgeS000G038082E2LogP4 * (q11EdgeS000G038082E2LogY ^ 2)) = N3.frac (35832107886302640173873772875643979655147119389247741656686054765714372214499116540060167901313186845083504001) (419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35832107886302640173873772875643979655147119389247741656686054765714372214499116540060167901313186845083504001 : Int) * 419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849 = (35832107886302640173873772875643979655147119389247741656686054765714372214499116540060167901313186845083504001 : Int) * 419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849 := rfl
  have hBridge19 : (q11EdgeS000G038082E2LogP4 * (q11EdgeS000G038082E2LogY ^ 2)) = q11EdgeS000G038082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 4 q11EdgeS000G038082E2LogP4 q11EdgeS000G038082E2LogP5 q11EdgeS000G038082E2LogP4_exact hBridge19
theorem q11EdgeS000G038082E2LogP6_exact : (q11EdgeS000G038082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082E2LogP6 := by
  have hBridge1 : q11EdgeS000G038082E2LogP6 = N3.frac (291827912430760511012828386325192361218708317107998814077122676163235853503074317775621863242055447656583942907624773251656614124801) (88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481) := rfl
  have hBridge2 : q11EdgeS000G038082E2LogP5 = N3.frac (35832107886302640173873772875643979655147119389247741656686054765714372214499116540060167901313186845083504001) (419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849) := rfl
  have hBridge3 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hInt4 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge8 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge10 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge9.trans hBridge8
  have hInt11 : (419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35832107886302640173873772875643979655147119389247741656686054765714372214499116540060167901313186845083504001 : Int) * (8144313288985047420801 : Int) * (88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481 : Int) = (291827912430760511012828386325192361218708317107998814077122676163235853503074317775621863242055447656583942907624773251656614124801 : Int) * 419710019972203859209864070457399568551331372886845854183962016753550787065259649410427521574086993875556984340286849 * 211149407692598983479169 := rfl
  have hBridge15 : (q11EdgeS000G038082E2LogP5 * (q11EdgeS000G038082E2LogY ^ 2)) = N3.frac (291827912430760511012828386325192361218708317107998814077122676163235853503074317775621863242055447656583942907624773251656614124801) (88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (291827912430760511012828386325192361218708317107998814077122676163235853503074317775621863242055447656583942907624773251656614124801 : Int) * 88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481 = (291827912430760511012828386325192361218708317107998814077122676163235853503074317775621863242055447656583942907624773251656614124801 : Int) * 88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481 := rfl
  have hBridge19 : (q11EdgeS000G038082E2LogP5 * (q11EdgeS000G038082E2LogY ^ 2)) = q11EdgeS000G038082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2LogY ^ 2) 5 q11EdgeS000G038082E2LogP5 q11EdgeS000G038082E2LogP6 q11EdgeS000G038082E2LogP5_exact hBridge19
def q11EdgeS000G038082E2LogPositive : QI := ⟨((-980905339731 : Rat) / 549755813888), ((-1961810676501 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082E2LogPositive_exact : logPos q11EdgeS000G038082E2LogArgument q11EdgeS000G038082E2LogK = q11EdgeS000G038082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082E2LogArgument q11EdgeS000G038082E2LogK q11EdgeS000G038082E2LogDown q11EdgeS000G038082E2LogUp q11EdgeS000G038082E2LogY q11EdgeS000G038082E2LogH0 q11EdgeS000G038082E2LogP6 q11EdgeS000G038082E2LogPositive
    q11EdgeS000G038082E2LogDown_exact q11EdgeS000G038082E2LogUp_exact q11EdgeS000G038082E2LogY_exact q11EdgeS000G038082E2LogH0_exact q11EdgeS000G038082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E2LogDown = N3.frac (184632057793) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G038082E2LogUp = N3.frac (738528231173) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082E2LogY = N3.frac (-90245849151) (459509964737) := rfl
  have hBridge7 : q11EdgeS000G038082E2LogH0 = N3.frac (163715363120177088336368099483516111538998359095938019050996395550293541030685514210674413017907103563138836999149826828) (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865) := rfl
  have hBridge8 : q11EdgeS000G038082E2LogP6 = N3.frac (291827912430760511012828386325192361218708317107998814077122676163235853503074317775621863242055447656583942907624773251656614124801) (88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (184632057793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184632057792 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (459509964737 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459509964736 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-90245849151 : Int) * 1 < (0 : Int) * 459509964737 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90245849150 rfl
  have hBridge16 : q11EdgeS000G038082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G038082E2LogY) = N3.frac (90245849151) (459509964737) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-90245849151) (459509964737))
  have hInt18 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-90245849151 : Int) * (163715363120177088336368099483516111538998359095938019050996395550293541030685514210674413017907103563138836999149826828 : Int) * (74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505 : Int) = (-14774631963844690198410277053197956013026536368608551204121984889076518537624873977577389911189515129890362087894852787167460823028 : Int) * 459509964737 * 161588357689298485795797667126098833892262578561435653860825376450117053020124965023014595806023492642089438971010436865 := rfl
  have hBridge22 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogH0) = N3.frac (-14774631963844690198410277053197956013026536368608551204121984889076518537624873977577389911189515129890362087894852787167460823028) (74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14774631963844690198410277053197956013026536368608551204121984889076518537624873977577389911189515129890362087894852787167460823028 : Int) * (74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505 : Int) = (-29549263927689380396820554106395912026053072737217102408243969778153037075249747955154779822379030259780724175789705574334921646056 : Int) * 1 * 74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogH0)) = N3.frac (-29549263927689380396820554106395912026053072737217102408243969778153037075249747955154779822379030259780724175789705574334921646056) (74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40722472504199251310541062440757330349998561466763889786236193624706761225632503889312224483203190277315440836511485908292778975701495358065138886114497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90245849151 : Int) * (291827912430760511012828386325192361218708317107998814077122676163235853503074317775621863242055447656583942907624773251656614124801 : Int) * (40722472504199251310541062440757330349998561466763889786236193624706761225632503889312224483203190277315440836511485908292778975701495358065138886114497 : Int) = (26336257763277650809071384778154061061601053304797533550690908313148806287273179796721008535360087728393850963610301614579582559158206933893951 : Int) * 459509964737 * 88621522119779734544044398745174127442436111225845966231948164048431742650825977640070235696720227309004845235031541057234905175025476148481 := rfl
  have hBridge32 : ((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) = N3.frac (26336257763277650809071384778154061061601053304797533550690908313148806287273179796721008535360087728393850963610301614579582559158206933893951) (40722472504199251310541062440757330349998561466763889786236193624706761225632503889312224483203190277315440836511485908292778975701495358065138886114497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (459509964737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-90245849151 : Int) * (-90245849151 : Int) * (211149407692598983479169 : Int) = (8144313288985047420801 : Int) * 459509964737 * 459509964737 := rfl
  have hBridge37 : (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) = N3.frac (8144313288985047420801) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G038082E2LogY ^ 2) = (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogY) := pow_two q11EdgeS000G038082E2LogY
  have hBridge39 : (q11EdgeS000G038082E2LogY ^ 2) = N3.frac (8144313288985047420801) (211149407692598983479169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 211149407692598983479169 - (8144313288985047420801 : Int) * 1) * (211149407692598983479169 : Int) = (203005094403613936058368 : Int) * 1 * 211149407692598983479169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2)) = N3.frac (203005094403613936058368) (211149407692598983479169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (40722472504199251310541062440757330349998561466763889786236193624706761225632503889312224483203190277315440836511485908292778975701495358065138886114497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (211149407692598983479169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (39151752616321947600743491257860583438700899209315793287410214881842786107863776648783536314049391934421832362861319128683702023557746376229988685840384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (203005094403613936058368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (26336257763277650809071384778154061061601053304797533550690908313148806287273179796721008535360087728393850963610301614579582559158206933893951 : Int) * 211149407692598983479169 * (39151752616321947600743491257860583438700899209315793287410214881842786107863776648783536314049391934421832362861319128683702023557746376229988685840384 : Int) = (26336257763277650809071384778154061061601053304797533550690908313148806287273179796721008535360087728393850963610301614579582559158206933893951 : Int) * 40722472504199251310541062440757330349998561466763889786236193624706761225632503889312224483203190277315440836511485908292778975701495358065138886114497 * (203005094403613936058368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) / ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2))) = N3.frac (26336257763277650809071384778154061061601053304797533550690908313148806287273179796721008535360087728393850963610301614579582559158206933893951) (39151752616321947600743491257860583438700899209315793287410214881842786107863776648783536314049391934421832362861319128683702023557746376229988685840384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39151752616321947600743491257860583438700899209315793287410214881842786107863776648783536314049391934421832362861319128683702023557746376229988685840384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19575876308160973800371745628930291719350449604657896643705107440921393053931888324391768157024695967210916181430659564341851011778873188114994342920192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (26336257763277650809071384778154061061601053304797533550690908313148806287273179796721008535360087728393850963610301614579582559158206933893951 : Int) * (19575876308160973800371745628930291719350449604657896643705107440921393053931888324391768157024695967210916181430659564341851011778873188114994342920192 : Int) = (26336257763277650809071384778154061061601053304797533550690908313148806287273179796721008535360087728393850963610301614579582559158206933893951 : Int) * 1 * 39151752616321947600743491257860583438700899209315793287410214881842786107863776648783536314049391934421832362861319128683702023557746376229988685840384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) / ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2)))) = N3.frac (26336257763277650809071384778154061061601053304797533550690908313148806287273179796721008535360087728393850963610301614579582559158206933893951) (19575876308160973800371745628930291719350449604657896643705107440921393053931888324391768157024695967210916181430659564341851011778873188114994342920192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G038082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G038082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G038082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G038082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((738528231173 : Int) * 274877906944 - (184632057793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G038082E2LogUp - q11EdgeS000G038082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (738528231172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (184632057793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (738528231172 : Int) = (1 : Int) * 1099511627776 * (184632057793 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G038082E2LogUp - q11EdgeS000G038082E2LogDown) / q11EdgeS000G038082E2LogDown) = N3.frac (1) (738528231172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19575876308160973800371745628930291719350449604657896643705107440921393053931888324391768157024695967210916181430659564341851011778873188114994342920192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29549263927689380396820554106395912026053072737217102408243969778153037075249747955154779822379030259780724175789705574334921646056 : Int) * 19575876308160973800371745628930291719350449604657896643705107440921393053931888324391768157024695967210916181430659564341851011778873188114994342920192 - (26336257763277650809071384778154061061601053304797533550690908313148806287273179796721008535360087728393850963610301614579582559158206933893951 : Int) * 74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505) * (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 : Int) = (-2999325566738402534732183327389656942414150213333769021493224216405715581380459565309783864531342187856576678621673383026918641648731711297430541075669439 : Int) * 74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505 * 19575876308160973800371745628930291719350449604657896643705107440921393053931888324391768157024695967210916181430659564341851011778873188114994342920192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) / ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2))))) = N3.frac (-2999325566738402534732183327389656942414150213333769021493224216405715581380459565309783864531342187856576678621673383026918641648731711297430541075669439) (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G038082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2999325566738402534732183327389656942414150213333769021493224216405715581380459565309783864531342187856576678621673383026918641648731711297430541075669439 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920) * (718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000 : Int) = (-1282446616996026068285969367658602811607297261932348970248853713364241581039259651442455297097964232294951851494165641158417375336111853269561764143306619699015751884687 : Int) * 7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) / ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2))))) + ((q11EdgeS000G038082E2LogK : Rat) * L2.hi)) = N3.frac (-1282446616996026068285969367658602811607297261932348970248853713364241581039259651442455297097964232294951851494165641158417375336111853269561764143306619699015751884687) (718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19575876308160973800371745628930291719350449604657896643705107440921393053931888324391768157024695967210916181430659564341851011778873188114994342920192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29549263927689380396820554106395912026053072737217102408243969778153037075249747955154779822379030259780724175789705574334921646056 : Int) * 19575876308160973800371745628930291719350449604657896643705107440921393053931888324391768157024695967210916181430659564341851011778873188114994342920192 + (26336257763277650809071384778154061061601053304797533550690908313148806287273179796721008535360087728393850963610301614579582559158206933893951 : Int) * 74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505) * (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 : Int) = (-2999325546459484057008392204404690663235523195900957976799123382373716180255878724109435421056165615629309127758408141046986398422453140745611201977327169 : Int) * 74251460543719290010294481403900539294210397931909989493682406638308037272799982029058795312262163196160097063569119409095114829505 * 19575876308160973800371745628930291719350449604657896643705107440921393053931888324391768157024695967210916181430659564341851011778873188114994342920192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) / ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2))))) = N3.frac (-2999325546459484057008392204404690663235523195900957976799123382373716180255878724109435421056165615629309127758408141046986398422453140745611201977327169) (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (738528231172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2999325546459484057008392204404690663235523195900957976799123382373716180255878724109435421056165615629309127758408141046986398422453140745611201977327169 : Int) * 738528231172 + (1 : Int) * 7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920) * (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 : Int) = (-2999325546449279013977495925083136925604834140441585286198781000303601955131971321841895422554911367708434756599825022657603518393730505124936367069535809 : Int) * 7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 * 738528231172 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) / ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2))))) + ((q11EdgeS000G038082E2LogUp - q11EdgeS000G038082E2LogDown) / q11EdgeS000G038082E2LogDown)) = N3.frac (-2999325546449279013977495925083136925604834140441585286198781000303601955131971321841895422554911367708434756599825022657603518393730505124936367069535809) (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G038082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2999325546449279013977495925083136925604834140441585286198781000303601955131971321841895422554911367708434756599825022657603518393730505124936367069535809 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920) * (718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000 : Int) = (-1282446615061104467870762379603964524383900739693955180965259289851048430837067232752975668093680482318038057596273893086358933342903653383522278280078454801588331683953 : Int) * 7536712378641974913143122067138162311949923097793290207826466364754736325763777004890830740454507947376202729850803932271612639534866177424272822024273920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) / ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2))))) + ((q11EdgeS000G038082E2LogUp - q11EdgeS000G038082E2LogDown) / q11EdgeS000G038082E2LogDown)) + ((q11EdgeS000G038082E2LogK : Rat) * L2.lo)) = N3.frac (-1282446615061104467870762379603964524383900739693955180965259289851048430837067232752975668093680482318038057596273893086358933342903653383522278280078454801588331683953) (718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1961810679462 : Int) * 718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000 ≤ (-1282446616996026068285969367658602811607297261932348970248853713364241581039259651442455297097964232294951851494165641158417375336111853269561764143306619699015751884687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294412652732414858853428472979364632547845435308027517777150316569293816135604731416404342190066720214195109700220620829587330673792563711636345963003460203256781733888 rfl
  have hInt115 : (-1282446616996026068285969367658602811607297261932348970248853713364241581039259651442455297097964232294951851494165641158417375336111853269561764143306619699015751884687 : Int) * 1099511627776 < ((-1961810679462 : Int)+1) * 718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424344249832775924946994392615324003464224562268999822904542413834104347255868753089328264741095918199825688968717437286525630097278505760130395028996539796743218266111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) / ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2))))) + ((q11EdgeS000G038082E2LogK : Rat) * L2.hi))) = N3.frac (-1961810679462) 1099511627776 := root129_rdn_cert (-1961810679462 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1961810676501 : Int)-1) * 718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000 < (-1282446615061104467870762379603964524383900739693955180965259289851048430837067232752975668093680482318038057596273893086358933342903653383522278280078454801588331683953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242779551234967709527277124590335554654390986200748589153997512816579974610362167340495840050544964211362906990655896090045241473479726570223098102770319928641791721471 rfl
  have hInt119 : (-1282446615061104467870762379603964524383900739693955180965259289851048430837067232752975668093680482318038057596273893086358933342903653383522278280078454801588331683953 : Int) * 1099511627776 ≤ (-1961810676501 : Int) * 718756902565190783800422865594688636012069997577027340681692730403398163391473484505732606931162638414020798668938058116112960771071069471766740992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475977351330223074273145741004353081357679011376278751527695217586818188781111317165236766880617674202657891678282162026067719297591342901543642889229680071358208278528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) / ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2))))) + ((q11EdgeS000G038082E2LogUp - q11EdgeS000G038082E2LogDown) / q11EdgeS000G038082E2LogDown)) + ((q11EdgeS000G038082E2LogK : Rat) * L2.lo))) = N3.frac (-1961810676501) 1099511627776 := root129_rup_cert (-1961810676501 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G038082E2LogPositive.lo = N3.frac (-980905339731) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G038082E2LogPositive.hi = N3.frac (-1961810676501) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1961810679462 : Int) * 549755813888 = (-980905339731 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) / ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2))))) + ((q11EdgeS000G038082E2LogK : Rat) * L2.hi))) = q11EdgeS000G038082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1961810676501 : Int) * 1099511627776 = (-1961810676501 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G038082E2LogY * q11EdgeS000G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082E2LogY) * q11EdgeS000G038082E2LogP6) / ((1 : Rat) - (q11EdgeS000G038082E2LogY ^ 2))))) + ((q11EdgeS000G038082E2LogUp - q11EdgeS000G038082E2LogDown) / q11EdgeS000G038082E2LogDown)) + ((q11EdgeS000G038082E2LogK : Rat) * L2.lo))) = q11EdgeS000G038082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G038082E2LogValue : QI := ⟨((-980905339731 : Rat) / 549755813888), ((-1961810676501 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082E2LogValue_exact : logI q11EdgeS000G038082E2LogArgument = q11EdgeS000G038082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082E2LogArgument q11EdgeS000G038082E2LogK q11EdgeS000G038082E2LogPositive q11EdgeS000G038082E2LogValue q11EdgeS000G038082E2LogK_exact q11EdgeS000G038082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E2LogArgument = N3.frac (16427248242794116987790185701986076497681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (16427248242794116987790185701986076497681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16427248242794116987790185701986076497680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082E2LogPositive.lo = N3.frac (-980905339731) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G038082E2LogPositive.hi = N3.frac (-1961810676501) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G038082E2LogValue.lo = N3.frac (-980905339731) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G038082E2LogValue.hi = N3.frac (-1961810676501) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-980905339731 : Int) * 549755813888 = (-980905339731 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G038082E2LogPositive.lo = q11EdgeS000G038082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1961810676501 : Int) * 1099511627776 = (-1961810676501 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G038082E2LogPositive.hi = q11EdgeS000G038082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082E2AtanMagnitude : Rat := ((126413750209905903209 : Rat) / 21137928012500000000)
def q11EdgeS000G038082E2AtanReduced : Rat := ((21137928012500000000 : Rat) / 126413750209905903209)
def q11EdgeS000G038082E2AtanRatio : Rat := ((-41862038159905903209 : Rat) / 526792928852123612836)
def q11EdgeS000G038082E2AtanDown : Rat := ((-43686802915 : Rat) / 549755813888)
def q11EdgeS000G038082E2AtanUp : Rat := ((-87373605829 : Rat) / 1099511627776)
def q11EdgeS000G038082E2AtanIndex : Nat := 1
theorem q11EdgeS000G038082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082E2AtanArgument = q11EdgeS000G038082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082E2AtanArgument = N3.frac (126413750209905903209) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (126413750209905903209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126413750209905903209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082E2AtanMagnitude = N3.frac (126413750209905903209) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126413750209905903209 : Int) * 21137928012500000000 = (126413750209905903209 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082E2AtanArgument = q11EdgeS000G038082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082E2AtanMagnitude = q11EdgeS000G038082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G038082E2AtanMagnitude = N3.frac (126413750209905903209) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (126413750209905903209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105275822197405903208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126413750209905903209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126413750209905903209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (126413750209905903209 : Int) = (21137928012500000000 : Int) * 1 * (126413750209905903209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082E2AtanMagnitude) = N3.frac (21137928012500000000) (126413750209905903209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082E2AtanReduced = N3.frac (21137928012500000000) (126413750209905903209) := rfl
  have hInt14 : (126413750209905903209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (126413750209905903209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 126413750209905903209 = (21137928012500000000 : Int) * 126413750209905903209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082E2AtanMagnitude) = q11EdgeS000G038082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082E2AtanIndex_exact : atIdx q11EdgeS000G038082E2AtanReduced = q11EdgeS000G038082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G038082E2AtanReduced = N3.frac (21137928012500000000) (126413750209905903209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (126413750209905903209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126413750209905903208 rfl
  have hInt12 : (1 : Int) * 126413750209905903209 ≤ (21137928012500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42689673890094096791 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS000G038082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (126413750209905903209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126413750209905903208 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (21137928012500000000 : Int) * 8 < (3 : Int) * 126413750209905903209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210137826529717709626 rfl
  have hBridge25 : q11EdgeS000G038082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS000G038082E2AtanIndex]
theorem q11EdgeS000G038082E2AtanRatio_exact : (q11EdgeS000G038082E2AtanReduced - (q11EdgeS000G038082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082E2AtanReduced * ((q11EdgeS000G038082E2AtanIndex : Rat) / 4)) = q11EdgeS000G038082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G038082E2AtanReduced = N3.frac (21137928012500000000) (126413750209905903209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS000G038082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS000G038082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS000G038082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (126413750209905903209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (505655000839623612836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 4 - (1 : Int) * 126413750209905903209) * (505655000839623612836 : Int) = (-41862038159905903209 : Int) * 126413750209905903209 * 4 := rfl
  have hBridge16 : (q11EdgeS000G038082E2AtanReduced - ((q11EdgeS000G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-41862038159905903209) (505655000839623612836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (126413750209905903209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126413750209905903209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (1 : Int) * (126413750209905903209 : Int) = (5284482003125000000 : Int) * 126413750209905903209 * 4 := rfl
  have hBridge22 : (q11EdgeS000G038082E2AtanReduced * ((q11EdgeS000G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (5284482003125000000) (126413750209905903209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (126413750209905903209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126413750209905903209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 126413750209905903209 + (5284482003125000000 : Int) * 1) * (126413750209905903209 : Int) = (131698232213030903209 : Int) * 1 * 126413750209905903209 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082E2AtanReduced * ((q11EdgeS000G038082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (131698232213030903209) (126413750209905903209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (505655000839623612836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (126413750209905903209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (526792928852123612836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131698232213030903209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-41862038159905903209 : Int) * 126413750209905903209 * (526792928852123612836 : Int) = (-41862038159905903209 : Int) * 505655000839623612836 * (131698232213030903209 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082E2AtanReduced - ((q11EdgeS000G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082E2AtanReduced * ((q11EdgeS000G038082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-41862038159905903209) (526792928852123612836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082E2AtanRatio = N3.frac (-41862038159905903209) (526792928852123612836) := rfl
  have hInt35 : (526792928852123612836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (526792928852123612836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-41862038159905903209 : Int) * 526792928852123612836 = (-41862038159905903209 : Int) * 526792928852123612836 := rfl
  have hBridge38 : ((q11EdgeS000G038082E2AtanReduced - ((q11EdgeS000G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082E2AtanReduced * ((q11EdgeS000G038082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082E2AtanDown_exact : rdn q11EdgeS000G038082E2AtanRatio = q11EdgeS000G038082E2AtanDown := by
  have hBridge1 : q11EdgeS000G038082E2AtanRatio = N3.frac (-41862038159905903209) (526792928852123612836) := rfl
  have hInt2 : 0 < (526792928852123612836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-87373605830 : Int) * 526792928852123612836 ≤ (-41862038159905903209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337515490049100500696 rfl
  have hInt4 : (-41862038159905903209 : Int) * 1099511627776 < ((-87373605830 : Int)+1) * 526792928852123612836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189277438803023112139 rfl
  have hBridge5 : (rdn q11EdgeS000G038082E2AtanRatio) = N3.frac (-87373605830) 1099511627776 := root129_rdn_cert (-87373605830 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87373605830 : Int) * 549755813888 = (-43686802915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082E2AtanRatio) = q11EdgeS000G038082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082E2AtanUp_exact : rup q11EdgeS000G038082E2AtanRatio = q11EdgeS000G038082E2AtanUp := by
  have hBridge1 : q11EdgeS000G038082E2AtanRatio = N3.frac (-41862038159905903209) (526792928852123612836) := rfl
  have hInt2 : 0 < (526792928852123612836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-87373605829 : Int)-1) * 526792928852123612836 < (-41862038159905903209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337515490049100500695 rfl
  have hInt4 : (-41862038159905903209 : Int) * 1099511627776 ≤ (-87373605829 : Int) * 526792928852123612836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189277438803023112140 rfl
  have hBridge5 : (rup q11EdgeS000G038082E2AtanRatio) = N3.frac (-87373605829) 1099511627776 := root129_rup_cert (-87373605829 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082E2AtanUp = N3.frac (-87373605829) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87373605829 : Int) * 1099511627776 = (-87373605829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082E2AtanRatio) = q11EdgeS000G038082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082E2AtanH0 : Rat := ((249127592911404341239570397965148436979825685513599806792378230470702912879719271971153027782807016387887874887218828751 : Rat) / (99 * 2 ^ 390))
def q11EdgeS000G038082E2AtanH1 : Rat := ((274303520350589110715160168872007869642964213979808735924327579717103524182890743563972461429673 : Rat) / (99 * 2 ^ 312))
def q11EdgeS000G038082E2AtanH2 : Rat := ((2720823948427389968352499064915161214150143029523826546447826435983352091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS000G038082E2AtanH3 : Rat := ((8998855731719557328612570156807423405820158288239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G038082E2AtanH4 : Rat := ((3307369173199823757966959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G038082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082E2AtanP1 : Rat := ((1908536748934052497225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G038082E2AtanP2 : Rat := ((3642512522031762535902615116172258632700625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G038082E2AtanP3 : Rat := ((6951869006750076340356910925943081067338108954210082827068265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G038082E2AtanP4 : Rat := ((13267897473158191353512509125094838471521865389095571439672575091834888832580875390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G038082E2AtanP5 : Rat := ((25322269908611664583123158584141590131594065369881216989549389437970917286350131986469098787889828603515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G038082E2AtanP6 : Rat := ((48328482687012292961884846604296149666548577122530368148244385734041266128278440219065774990799806898354807299978503945556640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G038082E2AtanH6_exact : hsum (-q11EdgeS000G038082E2AtanDown ^ 2) 6 0 = q11EdgeS000G038082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge8 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (-1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082E2AtanH5_exact : hsum (-q11EdgeS000G038082E2AtanDown ^ 2) 5 1 = q11EdgeS000G038082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge8 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (-1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1908536748934052497225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH6)) = q11EdgeS000G038082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E2AtanDown ^ 2) 5 0 q11EdgeS000G038082E2AtanH6 q11EdgeS000G038082E2AtanH5 q11EdgeS000G038082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_88b02e2099d3a4e0 : q11EdgeS000G038082E2AtanH4 = N3.frac (3307369173199823757966959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanH4_exact : hsum (-q11EdgeS000G038082E2AtanDown ^ 2) 4 2 = q11EdgeS000G038082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge8 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (-1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E2AtanH4 = N3.frac (3307369173199823757966959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_88b02e2099d3a4e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1908536748934052497225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1908536748934052497225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH5) = N3.frac (-1908536748934052497225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1908536748934052497225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307369173199823757966959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH5)) = N3.frac (3307369173199823757966959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307369173199823757966959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307369173199823757966959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH5)) = q11EdgeS000G038082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E2AtanDown ^ 2) 4 1 q11EdgeS000G038082E2AtanH5 q11EdgeS000G038082E2AtanH4 q11EdgeS000G038082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3efe7fbf63786c08 : q11EdgeS000G038082E2AtanH3 = N3.frac (8998855731719557328612570156807423405820158288239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanH3_exact : hsum (-q11EdgeS000G038082E2AtanDown ^ 2) 3 3 = q11EdgeS000G038082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge8 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (-1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E2AtanH3 = N3.frac (8998855731719557328612570156807423405820158288239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3efe7fbf63786c08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E2AtanH4 = N3.frac (3307369173199823757966959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_88b02e2099d3a4e0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1908536748934052497225 : Int) * (3307369173199823757966959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6312235609343496824675677946368254042989188775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH4) = N3.frac (-6312235609343496824675677946368254042989188775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6312235609343496824675677946368254042989188775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8998855731719557328612570156807423405820158288239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH4)) = N3.frac (8998855731719557328612570156807423405820158288239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8998855731719557328612570156807423405820158288239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8998855731719557328612570156807423405820158288239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH4)) = q11EdgeS000G038082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E2AtanDown ^ 2) 3 2 q11EdgeS000G038082E2AtanH4 q11EdgeS000G038082E2AtanH3 q11EdgeS000G038082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e257e3dd375b8f2 : q11EdgeS000G038082E2AtanH2 = N3.frac (2720823948427389968352499064915161214150143029523826546447826435983352091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanH2_exact : hsum (-q11EdgeS000G038082E2AtanDown ^ 2) 2 4 = q11EdgeS000G038082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge8 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (-1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E2AtanH2 = N3.frac (2720823948427389968352499064915161214150143029523826546447826435983352091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e257e3dd375b8f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E2AtanH3 = N3.frac (8998855731719557328612570156807423405820158288239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3efe7fbf63786c08
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1908536748934052497225 : Int) * (8998855731719557328612570156807423405820158288239 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2453520980334658294332851309308173004099224691129305879306631328233825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH3) = N3.frac (-2453520980334658294332851309308173004099224691129305879306631328233825) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2453520980334658294332851309308173004099224691129305879306631328233825 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2720823948427389968352499064915161214150143029523826546447826435983352091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH3)) = N3.frac (2720823948427389968352499064915161214150143029523826546447826435983352091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2720823948427389968352499064915161214150143029523826546447826435983352091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2720823948427389968352499064915161214150143029523826546447826435983352091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH3)) = q11EdgeS000G038082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E2AtanDown ^ 2) 2 3 q11EdgeS000G038082E2AtanH3 q11EdgeS000G038082E2AtanH2 q11EdgeS000G038082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5f3a39ee34a03676 : q11EdgeS000G038082E2AtanH1 = N3.frac (274303520350589110715160168872007869642964213979808735924327579717103524182890743563972461429673) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanH1_exact : hsum (-q11EdgeS000G038082E2AtanDown ^ 2) 1 5 = q11EdgeS000G038082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge8 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (-1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E2AtanH1 = N3.frac (274303520350589110715160168872007869642964213979808735924327579717103524182890743563972461429673) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f3a39ee34a03676
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E2AtanH2 = N3.frac (2720823948427389968352499064915161214150143029523826546447826435983352091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e257e3dd375b8f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1908536748934052497225 : Int) * (2720823948427389968352499064915161214150143029523826546447826435983352091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-1038558498590704593573097938910957630040665855228535201658252541229487343519952337424995089495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH2) = N3.frac (-1038558498590704593573097938910957630040665855228535201658252541229487343519952337424995089495) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-1038558498590704593573097938910957630040665855228535201658252541229487343519952337424995089495 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (274303520350589110715160168872007869642964213979808735924327579717103524182890743563972461429673 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH2)) = N3.frac (274303520350589110715160168872007869642964213979808735924327579717103524182890743563972461429673) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (274303520350589110715160168872007869642964213979808735924327579717103524182890743563972461429673 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (274303520350589110715160168872007869642964213979808735924327579717103524182890743563972461429673 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH2)) = q11EdgeS000G038082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E2AtanDown ^ 2) 1 4 q11EdgeS000G038082E2AtanH2 q11EdgeS000G038082E2AtanH1 q11EdgeS000G038082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_92f122dd0b7f080f : q11EdgeS000G038082E2AtanH0 = N3.frac (249127592911404341239570397965148436979825685513599806792378230470702912879719271971153027782807016387887874887218828751) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanH0_exact : hsum (-q11EdgeS000G038082E2AtanDown ^ 2) 0 6 = q11EdgeS000G038082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge8 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (-1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E2AtanH0 = N3.frac (249127592911404341239570397965148436979825685513599806792378230470702912879719271971153027782807016387887874887218828751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92f122dd0b7f080f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E2AtanH1 = N3.frac (274303520350589110715160168872007869642964213979808735924327579717103524182890743563972461429673) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f3a39ee34a03676
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1908536748934052497225 : Int) * (274303520350589110715160168872007869642964213979808735924327579717103524182890743563972461429673 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-523518348951079049429600109361500089159542504069263295742156538597980264487054462767763208143809112262920059365157425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH1) = N3.frac (-523518348951079049429600109361500089159542504069263295742156538597980264487054462767763208143809112262920059365157425) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-523518348951079049429600109361500089159542504069263295742156538597980264487054462767763208143809112262920059365157425 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (249127592911404341239570397965148436979825685513599806792378230470702912879719271971153027782807016387887874887218828751 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH1)) = N3.frac (249127592911404341239570397965148436979825685513599806792378230470702912879719271971153027782807016387887874887218828751) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (249127592911404341239570397965148436979825685513599806792378230470702912879719271971153027782807016387887874887218828751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (249127592911404341239570397965148436979825685513599806792378230470702912879719271971153027782807016387887874887218828751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082E2AtanDown ^ 2)) * q11EdgeS000G038082E2AtanH1)) = q11EdgeS000G038082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E2AtanDown ^ 2) 0 5 q11EdgeS000G038082E2AtanH1 q11EdgeS000G038082E2AtanH0 q11EdgeS000G038082E2AtanH1_exact hBridge33
theorem q11EdgeS000G038082E2AtanP0_exact : (q11EdgeS000G038082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G038082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a05835cadd5a1a47 : q11EdgeS000G038082E2AtanP1 = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanP1_exact : (q11EdgeS000G038082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G038082E2AtanP1 = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a05835cadd5a1a47
  have hBridge2 : q11EdgeS000G038082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge10 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1908536748934052497225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E2AtanP0 * (q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1908536748934052497225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1908536748934052497225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E2AtanP0 * (q11EdgeS000G038082E2AtanDown ^ 2)) = q11EdgeS000G038082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2AtanDown ^ 2) 0 q11EdgeS000G038082E2AtanP0 q11EdgeS000G038082E2AtanP1 q11EdgeS000G038082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d6cfd7eebe558bd5 : q11EdgeS000G038082E2AtanP2 = N3.frac (3642512522031762535902615116172258632700625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanP2_exact : (q11EdgeS000G038082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G038082E2AtanP2 = N3.frac (3642512522031762535902615116172258632700625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d6cfd7eebe558bd5
  have hBridge2 : q11EdgeS000G038082E2AtanP1 = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a05835cadd5a1a47
  have hBridge3 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge10 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1908536748934052497225 : Int) * (1908536748934052497225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3642512522031762535902615116172258632700625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E2AtanP1 * (q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (3642512522031762535902615116172258632700625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3642512522031762535902615116172258632700625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3642512522031762535902615116172258632700625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E2AtanP1 * (q11EdgeS000G038082E2AtanDown ^ 2)) = q11EdgeS000G038082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2AtanDown ^ 2) 1 q11EdgeS000G038082E2AtanP1 q11EdgeS000G038082E2AtanP2 q11EdgeS000G038082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_690f9169868d79b3 : q11EdgeS000G038082E2AtanP3 = N3.frac (6951869006750076340356910925943081067338108954210082827068265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanP3_exact : (q11EdgeS000G038082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G038082E2AtanP3 = N3.frac (6951869006750076340356910925943081067338108954210082827068265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_690f9169868d79b3
  have hBridge2 : q11EdgeS000G038082E2AtanP2 = N3.frac (3642512522031762535902615116172258632700625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d6cfd7eebe558bd5
  have hBridge3 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge10 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3642512522031762535902615116172258632700625 : Int) * (1908536748934052497225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6951869006750076340356910925943081067338108954210082827068265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E2AtanP2 * (q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (6951869006750076340356910925943081067338108954210082827068265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6951869006750076340356910925943081067338108954210082827068265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6951869006750076340356910925943081067338108954210082827068265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E2AtanP2 * (q11EdgeS000G038082E2AtanDown ^ 2)) = q11EdgeS000G038082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2AtanDown ^ 2) 2 q11EdgeS000G038082E2AtanP2 q11EdgeS000G038082E2AtanP3 q11EdgeS000G038082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8ecb409e7d48b72e : q11EdgeS000G038082E2AtanP4 = N3.frac (13267897473158191353512509125094838471521865389095571439672575091834888832580875390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanP4_exact : (q11EdgeS000G038082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G038082E2AtanP4 = N3.frac (13267897473158191353512509125094838471521865389095571439672575091834888832580875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8ecb409e7d48b72e
  have hBridge2 : q11EdgeS000G038082E2AtanP3 = N3.frac (6951869006750076340356910925943081067338108954210082827068265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_690f9169868d79b3
  have hBridge3 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge10 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6951869006750076340356910925943081067338108954210082827068265625 : Int) * (1908536748934052497225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (13267897473158191353512509125094838471521865389095571439672575091834888832580875390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E2AtanP3 * (q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (13267897473158191353512509125094838471521865389095571439672575091834888832580875390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13267897473158191353512509125094838471521865389095571439672575091834888832580875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (13267897473158191353512509125094838471521865389095571439672575091834888832580875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E2AtanP3 * (q11EdgeS000G038082E2AtanDown ^ 2)) = q11EdgeS000G038082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2AtanDown ^ 2) 3 q11EdgeS000G038082E2AtanP3 q11EdgeS000G038082E2AtanP4 q11EdgeS000G038082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_39a815267b3ca9b3 : q11EdgeS000G038082E2AtanP5 = N3.frac (25322269908611664583123158584141590131594065369881216989549389437970917286350131986469098787889828603515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanP5_exact : (q11EdgeS000G038082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G038082E2AtanP5 = N3.frac (25322269908611664583123158584141590131594065369881216989549389437970917286350131986469098787889828603515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_39a815267b3ca9b3
  have hBridge2 : q11EdgeS000G038082E2AtanP4 = N3.frac (13267897473158191353512509125094838471521865389095571439672575091834888832580875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8ecb409e7d48b72e
  have hBridge3 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge10 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13267897473158191353512509125094838471521865389095571439672575091834888832580875390625 : Int) * (1908536748934052497225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (25322269908611664583123158584141590131594065369881216989549389437970917286350131986469098787889828603515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E2AtanP4 * (q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (25322269908611664583123158584141590131594065369881216989549389437970917286350131986469098787889828603515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25322269908611664583123158584141590131594065369881216989549389437970917286350131986469098787889828603515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (25322269908611664583123158584141590131594065369881216989549389437970917286350131986469098787889828603515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E2AtanP4 * (q11EdgeS000G038082E2AtanDown ^ 2)) = q11EdgeS000G038082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2AtanDown ^ 2) 4 q11EdgeS000G038082E2AtanP4 q11EdgeS000G038082E2AtanP5 q11EdgeS000G038082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_38cd0770d07c79e7 : q11EdgeS000G038082E2AtanP6 = N3.frac (48328482687012292961884846604296149666548577122530368148244385734041266128278440219065774990799806898354807299978503945556640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanP6_exact : (q11EdgeS000G038082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G038082E2AtanP6 = N3.frac (48328482687012292961884846604296149666548577122530368148244385734041266128278440219065774990799806898354807299978503945556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_38cd0770d07c79e7
  have hBridge2 : q11EdgeS000G038082E2AtanP5 = N3.frac (25322269908611664583123158584141590131594065369881216989549389437970917286350131986469098787889828603515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_39a815267b3ca9b3
  have hBridge3 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43686802915 : Int) * (-43686802915 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1908536748934052497225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E2AtanDown ^ 2) = (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanDown) := pow_two q11EdgeS000G038082E2AtanDown
  have hBridge10 : (q11EdgeS000G038082E2AtanDown ^ 2) = N3.frac (1908536748934052497225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25322269908611664583123158584141590131594065369881216989549389437970917286350131986469098787889828603515625 : Int) * (1908536748934052497225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (48328482687012292961884846604296149666548577122530368148244385734041266128278440219065774990799806898354807299978503945556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E2AtanP5 * (q11EdgeS000G038082E2AtanDown ^ 2)) = N3.frac (48328482687012292961884846604296149666548577122530368148244385734041266128278440219065774990799806898354807299978503945556640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48328482687012292961884846604296149666548577122530368148244385734041266128278440219065774990799806898354807299978503945556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (48328482687012292961884846604296149666548577122530368148244385734041266128278440219065774990799806898354807299978503945556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E2AtanP5 * (q11EdgeS000G038082E2AtanDown ^ 2)) = q11EdgeS000G038082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E2AtanDown ^ 2) 5 q11EdgeS000G038082E2AtanP5 q11EdgeS000G038082E2AtanP6 q11EdgeS000G038082E2AtanP5_exact hBridge19
def q11EdgeS000G038082E2AtanSeries : QI := ⟨((-42761714470685148303608604922761031022519905753902139212326251815811945447232180569518735699545945105234455969344528014334919924584315128994393393203800505 : Rat) / (1287 * 2 ^ 507)), ((-42761714470194289542128277628446414183430289290988980720652774764135999979051282079167377554474606782939994953338746689107661918274876459465881093009806919 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS000G038082E2AtanShifted : QI := ⟨((42601524420248028586267570428552684927460964660171332403194412792016661508144246174198558154093652293593132059219252957877894579276108446655493661023051588839451751977971 : Rat) / (613689422607421875 * 2 ^ 507)), ((42601524420482088283685219623594043156757936028344140687740596635567270195784215744349280438048453498866265232143572043805893572149450074369679913685080635003042305567757 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS000G038082E2AtanPositive : QI := ⟨((361300766638050573023042051370152442211012585978002234833460964585704652833385386177536286451249247245530303301580149608158204074679025361719601824223243586249136121680883 : Rat) / (613689422607421875 * 2 ^ 507)), ((361300766638284632721745361488155938680881754349293060729366651088330403239795190949939121832119580723793783339990137227488666190865407093007049371189030719833269221354509 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS000G038082E2AtanValue : QI := ⟨((772471160451 : Rat) / 549755813888), ((193117790113 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c2bac4666bee765a : q11EdgeS000G038082E2AtanSeries.lo = N3.frac (-42761714470685148303608604922761031022519905753902139212326251815811945447232180569518735699545945105234455969344528014334919924584315128994393393203800505) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa67ddf119f3a6c9 : q11EdgeS000G038082E2AtanSeries.hi = N3.frac (-42761714470194289542128277628446414183430289290988980720652774764135999979051282079167377554474606782939994953338746689107661918274876459465881093009806919) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanSeries_exact : atser q11EdgeS000G038082E2AtanRatio = q11EdgeS000G038082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082E2AtanRatio q11EdgeS000G038082E2AtanDown q11EdgeS000G038082E2AtanUp q11EdgeS000G038082E2AtanH0 q11EdgeS000G038082E2AtanP6 q11EdgeS000G038082E2AtanSeries
    q11EdgeS000G038082E2AtanDown_exact q11EdgeS000G038082E2AtanUp_exact q11EdgeS000G038082E2AtanH0_exact q11EdgeS000G038082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E2AtanDown = N3.frac (-43686802915) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G038082E2AtanUp = N3.frac (-87373605829) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082E2AtanH0 = N3.frac (249127592911404341239570397965148436979825685513599806792378230470702912879719271971153027782807016387887874887218828751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92f122dd0b7f080f
  have hBridge7 : q11EdgeS000G038082E2AtanP6 = N3.frac (48328482687012292961884846604296149666548577122530368148244385734041266128278440219065774990799806898354807299978503945556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_38cd0770d07c79e7
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-43686802915 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43686802914 rfl
  have hBridge11 : q11EdgeS000G038082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-43686802915 : Int) * (249127592911404341239570397965148436979825685513599806792378230470702912879719271971153027782807016387887874887218828751 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (-10883588052208872511608518775171556805057942554087405311520706078710045836492710935131045890053009550416832783316106824122072609165 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanH0) = N3.frac (-10883588052208872511608518775171556805057942554087405311520706078710045836492710935131045890053009550416832783316106824122072609165) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS000G038082E2AtanDown) = N3.frac (43686802915) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-43686802915) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (43686802915 : Int) * (48328482687012292961884846604296149666548577122530368148244385734041266128278440219065774990799806898354807299978503945556640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2111316898328495672808104900526892882775850657025661999394745982818298399823165326093935937444807102188483904256964185606082848953857421875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS000G038082E2AtanDown) * q11EdgeS000G038082E2AtanP6) = N3.frac (2111316898328495672808104900526892882775850657025661999394745982818298399823165326093935937444807102188483904256964185606082848953857421875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2111316898328495672808104900526892882775850657025661999394745982818298399823165326093935937444807102188483904256964185606082848953857421875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2111316898328495672808104900526892882775850657025661999394745982818298399823165326093935937444807102188483904256964185606082848953857421875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS000G038082E2AtanDown) * q11EdgeS000G038082E2AtanP6) / (13 : Rat)) = N3.frac (2111316898328495672808104900526892882775850657025661999394745982818298399823165326093935937444807102188483904256964185606082848953857421875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-10883588052208872511608518775171556805057942554087405311520706078710045836492710935131045890053009550416832783316106824122072609165 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2111316898328495672808104900526892882775850657025661999394745982818298399823165326093935937444807102188483904256964185606082848953857421875 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-42761714470685148303608604922761031022519905753902139212326251815811945447232180569518735699545945105234455969344528014334919924584315128994393393203800505 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanH0) - (((-q11EdgeS000G038082E2AtanDown) * q11EdgeS000G038082E2AtanP6) / (13 : Rat))) = N3.frac (-42761714470685148303608604922761031022519905753902139212326251815811945447232180569518735699545945105234455969344528014334919924584315128994393393203800505) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-10883588052208872511608518775171556805057942554087405311520706078710045836492710935131045890053009550416832783316106824122072609165 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2111316898328495672808104900526892882775850657025661999394745982818298399823165326093935937444807102188483904256964185606082848953857421875 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-42761714470684730262862735880617815017749601429111349593896160734736065287527582546435570712811378505918841897538294694521877045675565124590300529434269255 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanH0) + (((-q11EdgeS000G038082E2AtanDown) * q11EdgeS000G038082E2AtanP6) / (13 : Rat))) = N3.frac (-42761714470684730262862735880617815017749601429111349593896160734736065287527582546435570712811378505918841897538294694521877045675565124590300529434269255) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-87373605829 : Int) * 549755813888 - (-43686802915 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS000G038082E2AtanUp - q11EdgeS000G038082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-42761714470684730262862735880617815017749601429111349593896160734736065287527582546435570712811378505918841897538294694521877045675565124590300529434269255 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-42761714470194289542128277628446414183430289290988980720652774764135999979051282079167377554474606782939994953338746689107661918274876459465881093009806919 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanH0) + (((-q11EdgeS000G038082E2AtanDown) * q11EdgeS000G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G038082E2AtanUp - q11EdgeS000G038082E2AtanDown)) = N3.frac (-42761714470194289542128277628446414183430289290988980720652774764135999979051282079167377554474606782939994953338746689107661918274876459465881093009806919) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS000G038082E2AtanSeries.lo = N3.frac (-42761714470685148303608604922761031022519905753902139212326251815811945447232180569518735699545945105234455969344528014334919924584315128994393393203800505) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2bac4666bee765a
  have hBridge53 : q11EdgeS000G038082E2AtanSeries.hi = N3.frac (-42761714470194289542128277628446414183430289290988980720652774764135999979051282079167377554474606782939994953338746689107661918274876459465881093009806919) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa67ddf119f3a6c9
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-42761714470685148303608604922761031022519905753902139212326251815811945447232180569518735699545945105234455969344528014334919924584315128994393393203800505 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-42761714470685148303608604922761031022519905753902139212326251815811945447232180569518735699545945105234455969344528014334919924584315128994393393203800505 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanH0) - (((-q11EdgeS000G038082E2AtanDown) * q11EdgeS000G038082E2AtanP6) / (13 : Rat))) = q11EdgeS000G038082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-42761714470194289542128277628446414183430289290988980720652774764135999979051282079167377554474606782939994953338746689107661918274876459465881093009806919 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-42761714470194289542128277628446414183430289290988980720652774764135999979051282079167377554474606782939994953338746689107661918274876459465881093009806919 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS000G038082E2AtanDown * q11EdgeS000G038082E2AtanH0) + (((-q11EdgeS000G038082E2AtanDown) * q11EdgeS000G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G038082E2AtanUp - q11EdgeS000G038082E2AtanDown)) = q11EdgeS000G038082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d7e6ab60f6c21922 : q11EdgeS000G038082E2AtanShifted.lo = N3.frac (42601524420248028586267570428552684927460964660171332403194412792016661508144246174198558154093652293593132059219252957877894579276108446655493661023051588839451751977971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64477c0fe2aab0b7 : q11EdgeS000G038082E2AtanShifted.hi = N3.frac (42601524420482088283685219623594043156757936028344140687740596635567270195784215744349280438048453498866265232143572043805893572149450074369679913685080635003042305567757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanShifted_exact : atanS q11EdgeS000G038082E2AtanReduced = q11EdgeS000G038082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082E2AtanReduced q11EdgeS000G038082E2AtanRatio q11EdgeS000G038082E2AtanIndex q11EdgeS000G038082E2AtanSeries q11EdgeS000G038082E2AtanShifted
    q11EdgeS000G038082E2AtanIndex_exact q11EdgeS000G038082E2AtanRatio_exact q11EdgeS000G038082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G038082E2AtanSeries.lo = N3.frac (-42761714470685148303608604922761031022519905753902139212326251815811945447232180569518735699545945105234455969344528014334919924584315128994393393203800505) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2bac4666bee765a
  have hBridge9 : q11EdgeS000G038082E2AtanSeries.hi = N3.frac (-42761714470194289542128277628446414183430289290988980720652774764135999979051282079167377554474606782939994953338746689107661918274876459465881093009806919) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa67ddf119f3a6c9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-42761714470685148303608604922761031022519905753902139212326251815811945447232180569518735699545945105234455969344528014334919924584315128994393393203800505 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (42601524420248028586267570428552684927460964660171332403194412792016661508144246174198558154093652293593132059219252957877894579276108446655493661023051588839451751977971 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS000G038082E2AtanSeries.lo) = N3.frac (42601524420248028586267570428552684927460964660171332403194412792016661508144246174198558154093652293593132059219252957877894579276108446655493661023051588839451751977971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-42761714470194289542128277628446414183430289290988980720652774764135999979051282079167377554474606782939994953338746689107661918274876459465881093009806919 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (42601524420482088283685219623594043156757936028344140687740596635567270195784215744349280438048453498866265232143572043805893572149450074369679913685080635003042305567757 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS000G038082E2AtanSeries.hi) = N3.frac (42601524420482088283685219623594043156757936028344140687740596635567270195784215744349280438048453498866265232143572043805893572149450074369679913685080635003042305567757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS000G038082E2AtanShifted.lo = N3.frac (42601524420248028586267570428552684927460964660171332403194412792016661508144246174198558154093652293593132059219252957877894579276108446655493661023051588839451751977971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7e6ab60f6c21922
  have hBridge21 : q11EdgeS000G038082E2AtanShifted.hi = N3.frac (42601524420482088283685219623594043156757936028344140687740596635567270195784215744349280438048453498866265232143572043805893572149450074369679913685080635003042305567757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64477c0fe2aab0b7
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (42601524420248028586267570428552684927460964660171332403194412792016661508144246174198558154093652293593132059219252957877894579276108446655493661023051588839451751977971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (42601524420248028586267570428552684927460964660171332403194412792016661508144246174198558154093652293593132059219252957877894579276108446655493661023051588839451751977971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS000G038082E2AtanSeries.lo) = q11EdgeS000G038082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (42601524420482088283685219623594043156757936028344140687740596635567270195784215744349280438048453498866265232143572043805893572149450074369679913685080635003042305567757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (42601524420482088283685219623594043156757936028344140687740596635567270195784215744349280438048453498866265232143572043805893572149450074369679913685080635003042305567757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS000G038082E2AtanSeries.hi) = q11EdgeS000G038082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS000G038082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d376603e09546eda : q11EdgeS000G038082E2AtanPositive.lo = N3.frac (361300766638050573023042051370152442211012585978002234833460964585704652833385386177536286451249247245530303301580149608158204074679025361719601824223243586249136121680883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3413393f8a7f0c78 : q11EdgeS000G038082E2AtanPositive.hi = N3.frac (361300766638284632721745361488155938680881754349293060729366651088330403239795190949939121832119580723793783339990137227488666190865407093007049371189030719833269221354509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E2AtanPositive_exact : atanP q11EdgeS000G038082E2AtanMagnitude = q11EdgeS000G038082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082E2AtanMagnitude q11EdgeS000G038082E2AtanReduced q11EdgeS000G038082E2AtanShifted q11EdgeS000G038082E2AtanPositive
    q11EdgeS000G038082E2AtanReduced_exact q11EdgeS000G038082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E2AtanMagnitude = N3.frac (126413750209905903209) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (126413750209905903209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105275822197405903208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082E2AtanShifted.lo = N3.frac (42601524420248028586267570428552684927460964660171332403194412792016661508144246174198558154093652293593132059219252957877894579276108446655493661023051588839451751977971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7e6ab60f6c21922
  have hBridge24 : q11EdgeS000G038082E2AtanShifted.hi = N3.frac (42601524420482088283685219623594043156757936028344140687740596635567270195784215744349280438048453498866265232143572043805893572149450074369679913685080635003042305567757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64477c0fe2aab0b7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (42601524420482088283685219623594043156757936028344140687740596635567270195784215744349280438048453498866265232143572043805893572149450074369679913685080635003042305567757 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (361300766638050573023042051370152442211012585978002234833460964585704652833385386177536286451249247245530303301580149608158204074679025361719601824223243586249136121680883 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082E2AtanShifted.hi) = N3.frac (361300766638050573023042051370152442211012585978002234833460964585704652833385386177536286451249247245530303301580149608158204074679025361719601824223243586249136121680883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (42601524420248028586267570428552684927460964660171332403194412792016661508144246174198558154093652293593132059219252957877894579276108446655493661023051588839451751977971 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (361300766638284632721745361488155938680881754349293060729366651088330403239795190949939121832119580723793783339990137227488666190865407093007049371189030719833269221354509 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082E2AtanShifted.lo) = N3.frac (361300766638284632721745361488155938680881754349293060729366651088330403239795190949939121832119580723793783339990137227488666190865407093007049371189030719833269221354509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082E2AtanPositive.lo = N3.frac (361300766638050573023042051370152442211012585978002234833460964585704652833385386177536286451249247245530303301580149608158204074679025361719601824223243586249136121680883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d376603e09546eda
  have hBridge46 : q11EdgeS000G038082E2AtanPositive.hi = N3.frac (361300766638284632721745361488155938680881754349293060729366651088330403239795190949939121832119580723793783339990137227488666190865407093007049371189030719833269221354509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3413393f8a7f0c78
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (361300766638050573023042051370152442211012585978002234833460964585704652833385386177536286451249247245530303301580149608158204074679025361719601824223243586249136121680883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (361300766638050573023042051370152442211012585978002234833460964585704652833385386177536286451249247245530303301580149608158204074679025361719601824223243586249136121680883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082E2AtanShifted.hi) = q11EdgeS000G038082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (361300766638284632721745361488155938680881754349293060729366651088330403239795190949939121832119580723793783339990137227488666190865407093007049371189030719833269221354509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (361300766638284632721745361488155938680881754349293060729366651088330403239795190949939121832119580723793783339990137227488666190865407093007049371189030719833269221354509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082E2AtanShifted.lo) = q11EdgeS000G038082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082E2AtanValue_exact : atanI q11EdgeS000G038082E2AtanArgument = q11EdgeS000G038082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082E2AtanArgument q11EdgeS000G038082E2AtanMagnitude q11EdgeS000G038082E2AtanPositive q11EdgeS000G038082E2AtanValue
    q11EdgeS000G038082E2AtanMagnitude_exact q11EdgeS000G038082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E2AtanArgument = N3.frac (126413750209905903209) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (126413750209905903209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126413750209905903209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082E2AtanPositive.lo = N3.frac (361300766638050573023042051370152442211012585978002234833460964585704652833385386177536286451249247245530303301580149608158204074679025361719601824223243586249136121680883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d376603e09546eda
  have hBridge10 : q11EdgeS000G038082E2AtanPositive.hi = N3.frac (361300766638284632721745361488155938680881754349293060729366651088330403239795190949939121832119580723793783339990137227488666190865407093007049371189030719833269221354509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3413393f8a7f0c78
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1544942320902 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (361300766638050573023042051370152442211012585978002234833460964585704652833385386177536286451249247245530303301580149608158204074679025361719601824223243586249136121680883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 93044951539147359230711015280165361098410188137558700295175240317879015515306000229365624853330408512177109420282049292632688140384268477465447046603507423147272551006208 rfl
  have hInt13 : (361300766638050573023042051370152442211012585978002234833460964585704652833385386177536286451249247245530303301580149608158204074679025361719601824223243586249136121680883 : Int) * 1099511627776 < ((1544942320902 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164087233053280288883728385343438161173490343677469643458791800132543603867800454368703748243803298168315515242325971422019570720367349006643062170164492576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS000G038082E2AtanPositive.lo) = N3.frac (1544942320902) 1099511627776 := root129_rdn_cert (1544942320902 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1544942320904 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (361300766638284632721745361488155938680881754349293060729366651088330403239795190949939121832119580723793783339990137227488666190865407093007049371189030719833269221354509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 93264127264756335441626661501880892499900383425205256817999527352594385563214278049801546029623552678332974943717473208370644051203131513927758858042848891136250147241983 rfl
  have hInt17 : (361300766638284632721745361488155938680881754349293060729366651088330403239795190949939121832119580723793783339990137227488666190865407093007049371189030719833269221354509 : Int) * 1099511627776 ≤ (1544942320904 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 163868057327671312672812739121722629772000148389823086935967513097828233819892176548267827067510154002159649718890547506281614809548485970180750358725151108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS000G038082E2AtanPositive.hi) = N3.frac (1544942320904) 1099511627776 := root129_rup_cert (1544942320904 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082E2AtanValue.lo = N3.frac (772471160451) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G038082E2AtanValue.hi = N3.frac (193117790113) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1544942320902 : Int) * 549755813888 = (772471160451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082E2AtanPositive.lo) = q11EdgeS000G038082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1544942320904 : Int) * 137438953472 = (193117790113 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082E2AtanPositive.hi) = q11EdgeS000G038082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082E2 : EV := ⟨⟨((-736434058629 : Rat) / 1099511627776), ((-736434058029 : Rat) / 1099511627776)⟩, ⟨((-980905339731 : Rat) / 1099511627776), ((-1961810676501 : Rat) / 2199023255552)⟩, ⟨((772471160451 : Rat) / 549755813888), ((193117790113 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G038082E2AtU_exact : edge q11EdgeS000G038082E2U q11EdgeS000G038082Y = q11EdgeS000G038082E2 := by
  refine q11Edge082_exact q11EdgeS000G038082E2U q11EdgeS000G038082Y q11EdgeS000G038082E2LogArgument q11EdgeS000G038082E2AtanArgument q11EdgeS000G038082E2LogValue q11EdgeS000G038082E2AtanValue q11EdgeS000G038082E2
    q11EdgeS000G038082E2LogArgument_exact q11EdgeS000G038082E2AtanArgument_exact q11EdgeS000G038082E2LogValue_exact q11EdgeS000G038082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E2U = N3.frac (126413750209905903209) (312772648958280205000) := rfl
  have hBridge5 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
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
  have hInt17 : 0 < (312772648958280205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312772648958280204999 rfl
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (126413750209905903209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126413750209905903209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082E2LogValue.lo = N3.frac (-980905339731) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G038082E2LogValue.hi = N3.frac (-1961810676501) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-980905339731 : Int) * (1099511627776 : Int) = (-980905339731 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.lo) = N3.frac (-980905339731) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1961810676501 : Int) * (2199023255552 : Int) = (-1961810676501 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.hi) = N3.frac (-1961810676501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082E2AtanValue.lo = N3.frac (772471160451) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G038082E2AtanValue.hi = N3.frac (193117790113) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-980905339731 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2080416967507 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2080416967507) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (126413750209905903209 : Int) * (-2080416967507 : Int) * (343897164379930098913068974080000 : Int) = (-262993310862879823865885640029963 : Int) * 312772648958280205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.lo) - (1 : Rat))) = N3.frac (-262993310862879823865885640029963) (343897164379930098913068974080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (772471160451 : Int) * (1074678638687281559103340544 : Int) = (102052748633409843960234375 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082E2AtanValue.lo) = N3.frac (102052748633409843960234375) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-262993310862879823865885640029963 : Int) * 1074678638687281559103340544 + (102052748633409843960234375 : Int) * 343897164379930098913068974080000) * (343897164379930098913068974080000 : Int) = (-230336431300188673798610640029963 : Int) * 343897164379930098913068974080000 * 1074678638687281559103340544 := rfl
  have hBridge57 : ((q11EdgeS000G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E2AtanValue.lo)) = N3.frac (-230336431300188673798610640029963) (343897164379930098913068974080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1961810676501 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4160833932053 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4160833932053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (126413750209905903209 : Int) * (-4160833932053 : Int) * (687794328759860197826137948160000 : Int) = (-525986621351448533360239900658077 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.hi) - (1 : Rat))) = N3.frac (-525986621351448533360239900658077) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268669659671820389775835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (193117790113 : Int) * (268669659671820389775835136 : Int) = (25513187158385489002578125 : Int) * 62554529791656041 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082E2AtanValue.hi) = N3.frac (25513187158385489002578125) (268669659671820389775835136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268669659671820389775835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-525986621351448533360239900658077 : Int) * 268669659671820389775835136 + (25513187158385489002578125 : Int) * 687794328759860197826137948160000) * (687794328759860197826137948160000 : Int) = (-460672862225981681513639900658077 : Int) * 687794328759860197826137948160000 * 268669659671820389775835136 := rfl
  have hBridge77 : ((q11EdgeS000G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E2AtanValue.hi)) = N3.frac (-460672862225981681513639900658077) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343897164379930098913068974080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-736434058629 : Int) * 343897164379930098913068974080000 ≤ (-230336431300188673798610640029963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331048069639740005373797793267712 rfl
  have hInt80 : (-230336431300188673798610640029963 : Int) * 1099511627776 < ((-736434058629 : Int)+1) * 343897164379930098913068974080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12849094740190093539271180812287 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E2AtanValue.lo))) = N3.frac (-736434058629) 1099511627776 := root129_rdn_cert (-736434058629 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687794328759860197826137948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-736434058029 : Int)-1) * 687794328759860197826137948160000 < (-460672862225981681513639900658077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325681459961538846781395852853247 rfl
  have hInt84 : (-460672862225981681513639900658077 : Int) * 1099511627776 ≤ (-736434058029 : Int) * 687794328759860197826137948160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362112868798321351044742095306752 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E2AtanValue.hi))) = N3.frac (-736434058029) 1099511627776 := root129_rup_cert (-736434058029 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082E2.g.lo = N3.frac (-736434058629) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-736434058629 : Int) * 1099511627776 = (-736434058629 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E2AtanValue.lo))) = q11EdgeS000G038082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082E2.g.hi = N3.frac (-736434058029) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-736434058029 : Int) * 1099511627776 = (-736434058029 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E2AtanValue.hi))) = q11EdgeS000G038082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082E2.l.lo = N3.frac (-980905339731) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-980905339731 : Int) * 1099511627776 = (-980905339731 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.lo) = q11EdgeS000G038082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082E2.l.hi = N3.frac (-1961810676501) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1961810676501 : Int) * 2199023255552 = (-1961810676501 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E2LogValue.hi) = q11EdgeS000G038082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082E2.a.lo = N3.frac (772471160451) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (772471160451 : Int) * 549755813888 = (772471160451 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G038082E2AtanValue.lo = q11EdgeS000G038082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082E2.a.hi = N3.frac (193117790113) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (193117790113 : Int) * 137438953472 = (193117790113 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G038082E2AtanValue.hi = q11EdgeS000G038082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082E2_exact : edge (q11EdgeS000G038082X - 2) q11EdgeS000G038082Y = q11EdgeS000G038082E2 := by
  rw [q11EdgeS000G038082E2U_exact]
  exact q11EdgeS000G038082E2AtU_exact

end Li2Lean.P0.Q11Data
end
