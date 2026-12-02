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
def q11EdgeS000G038082F02U : Rat := ((1533890670522166825709 : Rat) / 312772648958280205000)
def q11EdgeS000G038082F02LogArgument : Rat := ((2353267401115604176749916913931013183352681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082F02AtanArgument : Rat := ((1533890670522166825709 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082F02U_exact : q11EdgeS000G038082X + frequencyEdge 2 = q11EdgeS000G038082F02U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 2 + (5 : Int) * 312772648958280205000) * (312772648958280205000 : Int) = (1533890670522166825709 : Int) * 312772648958280205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G038082X + frequencyEdge 2) = N3.frac (1533890670522166825709) (312772648958280205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082F02U = N3.frac (1533890670522166825709) (312772648958280205000) := rfl
  have hInt9 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1533890670522166825709 : Int) * 312772648958280205000 = (1533890670522166825709 : Int) * 312772648958280205000 := rfl
  have hBridge12 : (q11EdgeS000G038082X + frequencyEdge 2) = q11EdgeS000G038082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082F02LogArgument_exact : q11EdgeS000G038082F02U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082F02LogArgument := by
  have hBridge1 : q11EdgeS000G038082F02U = N3.frac (1533890670522166825709) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1533890670522166825709 : Int) * (1533890670522166825709 : Int) * (97826729936379579405966631294842025000000 : Int) = (2352820589114942544549760663931013183352681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082F02U * q11EdgeS000G038082F02U) = N3.frac (2352820589114942544549760663931013183352681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02U ^ 2) = (q11EdgeS000G038082F02U * q11EdgeS000G038082F02U) := pow_two q11EdgeS000G038082F02U
  have hBridge8 : (q11EdgeS000G038082F02U ^ 2) = N3.frac (2352820589114942544549760663931013183352681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2352820589114942544549760663931013183352681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (2353267401115604176749916913931013183352681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082F02U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (2353267401115604176749916913931013183352681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082F02LogArgument = N3.frac (2353267401115604176749916913931013183352681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2353267401115604176749916913931013183352681 : Int) * 97826729936379579405966631294842025000000 = (2353267401115604176749916913931013183352681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082F02U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082F02AtanArgument_exact : q11EdgeS000G038082F02U / q11EdgeS000G038082Y = q11EdgeS000G038082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G038082F02U = N3.frac (1533890670522166825709) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1533890670522166825709 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (1533890670522166825709 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082F02U / q11EdgeS000G038082Y) = N3.frac (1533890670522166825709) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082F02AtanArgument = N3.frac (1533890670522166825709) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1533890670522166825709 : Int) * 21137928012500000000 = (1533890670522166825709 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082F02U / q11EdgeS000G038082Y) = q11EdgeS000G038082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082F02LogK : Int := 5
def q11EdgeS000G038082F02LogDown : Rat := ((826539456699 : Rat) / 1099511627776)
def q11EdgeS000G038082F02LogUp : Rat := ((206634864175 : Rat) / 274877906944)
def q11EdgeS000G038082F02LogY : Rat := ((-272972171077 : Rat) / 1926051084475)
theorem q11EdgeS000G038082F02LogK_exact : logRed q11EdgeS000G038082F02LogArgument = q11EdgeS000G038082F02LogK := by
  have hBridge1 : q11EdgeS000G038082F02LogArgument = N3.frac (2353267401115604176749916913931013183352681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (24735241231841615385324429096395552957721 : Int) * 2353267401115604176749916913931013183352681 + (-595017710266700429104068506258703440006345 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082F02LogArgument.num = (2353267401115604176749916913931013183352681 : Int) ∧ q11EdgeS000G038082F02LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (24735241231841615385324429096395552957721) (-595017710266700429104068506258703440006345) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2353267401115604176749916913931013183352681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2353267401115604176749916913931013183352681 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2353267401115604176749916913931013183352681 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97826729936379579405966631294842025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97826729936379579405966631294842025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97826729936379579405966631294842025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565227678982073270495466100717472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2353267401115604176749916913931013183352681 : Int) * 1 * (1565227678982073270495466100717472400000000 : Int) = (2353267401115604176749916913931013183352681 : Int) * 97826729936379579405966631294842025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082F02LogArgument / pow2z (4 : Int)) = N3.frac (2353267401115604176749916913931013183352681) (1565227678982073270495466100717472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1565227678982073270495466100717472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565227678982073270495466100717472399999999 rfl
  have hInt41 : (4 : Int) * 1565227678982073270495466100717472400000000 < (2353267401115604176749916913931013183352681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798891487418519448267886338923149950058042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G038082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G038082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2353267401115604176749916913931013183352681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G038082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G038082F02LogDown_exact : rdn (q11EdgeS000G038082F02LogArgument / pow2z q11EdgeS000G038082F02LogK) = q11EdgeS000G038082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G038082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F02LogArgument = N3.frac (2353267401115604176749916913931013183352681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3130455357964146540990932201434944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2353267401115604176749916913931013183352681 : Int) * 1 * (3130455357964146540990932201434944800000000 : Int) = (2353267401115604176749916913931013183352681 : Int) * 97826729936379579405966631294842025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F02LogArgument / pow2z q11EdgeS000G038082F02LogK) = N3.frac (2353267401115604176749916913931013183352681) (3130455357964146540990932201434944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3130455357964146540990932201434944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826539456699 : Int) * 3130455357964146540990932201434944800000000 ≤ (2353267401115604176749916913931013183352681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 655822020140324449459493011966616203667456 rfl
  have hInt18 : (2353267401115604176749916913931013183352681 : Int) * 1099511627776 < ((826539456699 : Int)+1) * 3130455357964146540990932201434944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2474633337823822091531439189468328596332543 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082F02LogArgument / pow2z q11EdgeS000G038082F02LogK)) = N3.frac (826539456699) 1099511627776 := root129_rdn_cert (826539456699 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082F02LogDown = N3.frac (826539456699) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826539456699 : Int) * 1099511627776 = (826539456699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082F02LogArgument / pow2z q11EdgeS000G038082F02LogK)) = q11EdgeS000G038082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082F02LogUp_exact : rup (q11EdgeS000G038082F02LogArgument / pow2z q11EdgeS000G038082F02LogK) = q11EdgeS000G038082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G038082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F02LogArgument = N3.frac (2353267401115604176749916913931013183352681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3130455357964146540990932201434944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2353267401115604176749916913931013183352681 : Int) * 1 * (3130455357964146540990932201434944800000000 : Int) = (2353267401115604176749916913931013183352681 : Int) * 97826729936379579405966631294842025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F02LogArgument / pow2z q11EdgeS000G038082F02LogK) = N3.frac (2353267401115604176749916913931013183352681) (3130455357964146540990932201434944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3130455357964146540990932201434944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826539456700 : Int)-1) * 3130455357964146540990932201434944800000000 < (2353267401115604176749916913931013183352681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 655822020140324449459493011966616203667455 rfl
  have hInt18 : (2353267401115604176749916913931013183352681 : Int) * 1099511627776 ≤ (826539456700 : Int) * 3130455357964146540990932201434944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2474633337823822091531439189468328596332544 rfl
  have hBridge19 : (rup (q11EdgeS000G038082F02LogArgument / pow2z q11EdgeS000G038082F02LogK)) = N3.frac (826539456700) 1099511627776 := root129_rup_cert (826539456700 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082F02LogUp = N3.frac (206634864175) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826539456700 : Int) * 274877906944 = (206634864175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082F02LogArgument / pow2z q11EdgeS000G038082F02LogK)) = q11EdgeS000G038082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082F02LogY_exact : logCoordinate q11EdgeS000G038082F02LogDown = q11EdgeS000G038082F02LogY := by
  have hBridge1 : q11EdgeS000G038082F02LogDown = N3.frac (826539456699) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826539456699 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272972171077 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082F02LogDown - (1 : Rat)) = N3.frac (-272972171077) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826539456699 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926051084475 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082F02LogDown + (1 : Rat)) = N3.frac (1926051084475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272972171077 : Int) * 1099511627776 * (1926051084475 : Int) = (-272972171077 : Int) * 1099511627776 * (1926051084475 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082F02LogDown - (1 : Rat)) / (q11EdgeS000G038082F02LogDown + (1 : Rat))) = N3.frac (-272972171077) (1926051084475) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082F02LogDown = ((q11EdgeS000G038082F02LogDown - (1 : Rat)) / (q11EdgeS000G038082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082F02LogDown = N3.frac (-272972171077) (1926051084475) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt23 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272972171077 : Int) * 1926051084475 = (-272972171077 : Int) * 1926051084475 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082F02LogDown = q11EdgeS000G038082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082F02LogH0 : Rat := ((70023954803228056950696274578806769896548144510679895054704976504331585858949231733182625742299662334990750405610040456067716 : Rat) / 69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875)
def q11EdgeS000G038082F02LogH1 : Rat := ((6326076989112595015974041603406606776889758583998100834888491698973691225474493355665519738530980129 : Rat) / 18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875)
def q11EdgeS000G038082F02LogH2 : Rat := ((1025548618230412409814764751255845125687260799680408369965831185891582278176 : Rat) / 5054078752032718094699798257062004793520093661246781246334518385346435546875)
def q11EdgeS000G038082F02LogH3 : Rat := ((197719974037921025304209164491791156456945610215369 : Rat) / 1362405541337999196930792699963840198248532507421875)
def q11EdgeS000G038082F02LogH4 : Rat := ((41477024835722978044341236 : Rat) / 367257605220725035016536875)
def q11EdgeS000G038082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082F02LogP1 : Rat := ((74513806182490955339929 : Rat) / 3709672780007323586025625)
def q11EdgeS000G038082F02LogP2 : Rat := ((5552307311801827319211215900427960799941725041 : Rat) / 13761672134727264615462552524887274729783156640625)
def q11EdgeS000G038082F02LogP3 : Rat := ((413723550897228736980793125050032383194895395910921679842894806462089 : Rat) / 51051300525583011057573719768303078722425188497442234811459781670166015625)
def q11EdgeS000G038082F02LogP4 : Rat := ((30828116484688034094874856644124674676060954316494481244952363408461465003856181570846451681 : Rat) / 189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625)
def q11EdgeS000G038082F02LogP5 : Rat := ((2297120296711298571688223689827908984936240958993468104944193160732194604805728535798518351159404956823308828470649 : Rat) / 702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625)
def q11EdgeS000G038082F02LogP6 : Rat := ((171167176567011817256439433486735899074921068161299737696224536188322217788802053416534021291361572961730122716433978215624472232994243921 : Rat) / 2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625)
theorem q11EdgeS000G038082F02LogH6_exact : hsum (q11EdgeS000G038082F02LogY ^ 2) 6 0 = q11EdgeS000G038082F02LogH6 := by
  have hBridge1 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt2 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge6 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge8 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082F02LogH5_exact : hsum (q11EdgeS000G038082F02LogY ^ 2) 5 1 = q11EdgeS000G038082F02LogH5 := by
  have hBridge1 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt2 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge6 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge8 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74513806182490955339929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3709672780007323586025625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH6)) = q11EdgeS000G038082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 5 0 q11EdgeS000G038082F02LogH6 q11EdgeS000G038082F02LogH5 q11EdgeS000G038082F02LogH6_exact hBridge32
theorem q11EdgeS000G038082F02LogH4_exact : hsum (q11EdgeS000G038082F02LogY ^ 2) 4 2 = q11EdgeS000G038082F02LogH4 := by
  have hBridge1 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt2 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge6 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge8 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F02LogH4 = N3.frac (41477024835722978044341236) (367257605220725035016536875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40806400580080559446281875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74513806182490955339929 : Int) * (1 : Int) * (40806400580080559446281875 : Int) = (74513806182490955339929 : Int) * 3709672780007323586025625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH5) = N3.frac (74513806182490955339929) (40806400580080559446281875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40806400580080559446281875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367257605220725035016536875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40806400580080559446281875 + (74513806182490955339929 : Int) * 9) * (367257605220725035016536875 : Int) = (41477024835722978044341236 : Int) * 9 * 40806400580080559446281875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH5)) = N3.frac (41477024835722978044341236) (367257605220725035016536875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367257605220725035016536875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367257605220725035016536875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41477024835722978044341236 : Int) * 367257605220725035016536875 = (41477024835722978044341236 : Int) * 367257605220725035016536875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH5)) = q11EdgeS000G038082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 4 1 q11EdgeS000G038082F02LogH5 q11EdgeS000G038082F02LogH4 q11EdgeS000G038082F02LogH5_exact hBridge32
theorem q11EdgeS000G038082F02LogH3_exact : hsum (q11EdgeS000G038082F02LogY ^ 2) 3 3 = q11EdgeS000G038082F02LogH3 := by
  have hBridge1 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt2 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge6 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge8 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F02LogH3 = N3.frac (197719974037921025304209164491791156456945610215369) (1362405541337999196930792699963840198248532507421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F02LogH4 = N3.frac (41477024835722978044341236) (367257605220725035016536875) := rfl
  have hInt19 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367257605220725035016536875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1362405541337999196930792699963840198248532507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74513806182490955339929 : Int) * (41477024835722978044341236 : Int) * (1362405541337999196930792699963840198248532507421875 : Int) = (3090610989635425742667350211242556707155252012244 : Int) * 3709672780007323586025625 * 367257605220725035016536875 := rfl
  have hBridge23 : ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH4) = N3.frac (3090610989635425742667350211242556707155252012244) (1362405541337999196930792699963840198248532507421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1362405541337999196930792699963840198248532507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1362405541337999196930792699963840198248532507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1362405541337999196930792699963840198248532507421875 + (3090610989635425742667350211242556707155252012244 : Int) * 7) * (1362405541337999196930792699963840198248532507421875 : Int) = (197719974037921025304209164491791156456945610215369 : Int) * 7 * 1362405541337999196930792699963840198248532507421875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH4)) = N3.frac (197719974037921025304209164491791156456945610215369) (1362405541337999196930792699963840198248532507421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1362405541337999196930792699963840198248532507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1362405541337999196930792699963840198248532507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197719974037921025304209164491791156456945610215369 : Int) * 1362405541337999196930792699963840198248532507421875 = (197719974037921025304209164491791156456945610215369 : Int) * 1362405541337999196930792699963840198248532507421875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH4)) = q11EdgeS000G038082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 3 2 q11EdgeS000G038082F02LogH4 q11EdgeS000G038082F02LogH3 q11EdgeS000G038082F02LogH4_exact hBridge32
theorem q11EdgeS000G038082F02LogH2_exact : hsum (q11EdgeS000G038082F02LogY ^ 2) 2 4 = q11EdgeS000G038082F02LogH2 := by
  have hBridge1 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt2 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge6 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge8 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F02LogH2 = N3.frac (1025548618230412409814764751255845125687260799680408369965831185891582278176) (5054078752032718094699798257062004793520093661246781246334518385346435546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F02LogH3 = N3.frac (197719974037921025304209164491791156456945610215369) (1362405541337999196930792699963840198248532507421875) := rfl
  have hInt19 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1362405541337999196930792699963840198248532507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5054078752032718094699798257062004793520093661246781246334518385346435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74513806182490955339929 : Int) * (197719974037921025304209164491791156456945610215369 : Int) * (5054078752032718094699798257062004793520093661246781246334518385346435546875 : Int) = (14732867823868790874805099843444166983242067431052120698927508822295168801 : Int) * 3709672780007323586025625 * 1362405541337999196930792699963840198248532507421875 := rfl
  have hBridge23 : ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH3) = N3.frac (14732867823868790874805099843444166983242067431052120698927508822295168801) (5054078752032718094699798257062004793520093661246781246334518385346435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5054078752032718094699798257062004793520093661246781246334518385346435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5054078752032718094699798257062004793520093661246781246334518385346435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5054078752032718094699798257062004793520093661246781246334518385346435546875 + (14732867823868790874805099843444166983242067431052120698927508822295168801 : Int) * 5) * (5054078752032718094699798257062004793520093661246781246334518385346435546875 : Int) = (1025548618230412409814764751255845125687260799680408369965831185891582278176 : Int) * 5 * 5054078752032718094699798257062004793520093661246781246334518385346435546875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH3)) = N3.frac (1025548618230412409814764751255845125687260799680408369965831185891582278176) (5054078752032718094699798257062004793520093661246781246334518385346435546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5054078752032718094699798257062004793520093661246781246334518385346435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5054078752032718094699798257062004793520093661246781246334518385346435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1025548618230412409814764751255845125687260799680408369965831185891582278176 : Int) * 5054078752032718094699798257062004793520093661246781246334518385346435546875 = (1025548618230412409814764751255845125687260799680408369965831185891582278176 : Int) * 5054078752032718094699798257062004793520093661246781246334518385346435546875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH3)) = q11EdgeS000G038082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 2 3 q11EdgeS000G038082F02LogH3 q11EdgeS000G038082F02LogH2 q11EdgeS000G038082F02LogH3_exact hBridge32
theorem q11EdgeS000G038082F02LogH1_exact : hsum (q11EdgeS000G038082F02LogY ^ 2) 1 5 = q11EdgeS000G038082F02LogH1 := by
  have hBridge1 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt2 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge6 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge8 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F02LogH1 = N3.frac (6326076989112595015974041603406606776889758583998100834888491698973691225474493355665519738530980129) (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F02LogH2 = N3.frac (1025548618230412409814764751255845125687260799680408369965831185891582278176) (5054078752032718094699798257062004793520093661246781246334518385346435546875) := rfl
  have hInt19 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5054078752032718094699798257062004793520093661246781246334518385346435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74513806182490955339929 : Int) * (1025548618230412409814764751255845125687260799680408369965831185891582278176 : Int) * (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 : Int) = (76417530969542360693341963568109952674445961347202243677896466213894686185296903450353570318089504 : Int) * 3709672780007323586025625 * 5054078752032718094699798257062004793520093661246781246334518385346435546875 := rfl
  have hBridge23 : ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH2) = N3.frac (76417530969542360693341963568109952674445961347202243677896466213894686185296903450353570318089504) (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 + (76417530969542360693341963568109952674445961347202243677896466213894686185296903450353570318089504 : Int) * 3) * (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 : Int) = (6326076989112595015974041603406606776889758583998100834888491698973691225474493355665519738530980129 : Int) * 3 * 18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH2)) = N3.frac (6326076989112595015974041603406606776889758583998100834888491698973691225474493355665519738530980129) (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6326076989112595015974041603406606776889758583998100834888491698973691225474493355665519738530980129 : Int) * 18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 = (6326076989112595015974041603406606776889758583998100834888491698973691225474493355665519738530980129 : Int) * 18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH2)) = q11EdgeS000G038082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 1 4 q11EdgeS000G038082F02LogH2 q11EdgeS000G038082F02LogH1 q11EdgeS000G038082F02LogH2_exact hBridge32
theorem q11EdgeS000G038082F02LogH0_exact : hsum (q11EdgeS000G038082F02LogY ^ 2) 0 6 = q11EdgeS000G038082F02LogH0 := by
  have hBridge1 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt2 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge6 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge8 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F02LogH0 = N3.frac (70023954803228056950696274578806769896548144510679895054704976504331585858949231733182625742299662334990750405610040456067716) (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F02LogH1 = N3.frac (6326076989112595015974041603406606776889758583998100834888491698973691225474493355665519738530980129) (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875) := rfl
  have hInt19 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74513806182490955339929 : Int) * (6326076989112595015974041603406606776889758583998100834888491698973691225474493355665519738530980129 : Int) * (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 : Int) = (471380074662251850473955728897567255091891666743357598753938987334924614437000182204738043886942587876054294026330739270841 : Int) * 3709672780007323586025625 * 18748978374429157965842098919515490472645937867952695773631785698279389617867589356645498504638671875 := rfl
  have hBridge23 : ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH1) = N3.frac (471380074662251850473955728897567255091891666743357598753938987334924614437000182204738043886942587876054294026330739270841) (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 + (471380074662251850473955728897567255091891666743357598753938987334924614437000182204738043886942587876054294026330739270841 : Int) * 1) * (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 : Int) = (70023954803228056950696274578806769896548144510679895054704976504331585858949231733182625742299662334990750405610040456067716 : Int) * 1 * 69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH1)) = N3.frac (70023954803228056950696274578806769896548144510679895054704976504331585858949231733182625742299662334990750405610040456067716) (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70023954803228056950696274578806769896548144510679895054704976504331585858949231733182625742299662334990750405610040456067716 : Int) * 69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 = (70023954803228056950696274578806769896548144510679895054704976504331585858949231733182625742299662334990750405610040456067716 : Int) * 69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082F02LogY ^ 2) * q11EdgeS000G038082F02LogH1)) = q11EdgeS000G038082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 0 5 q11EdgeS000G038082F02LogH1 q11EdgeS000G038082F02LogH0 q11EdgeS000G038082F02LogH1_exact hBridge32
theorem q11EdgeS000G038082F02LogP0_exact : (q11EdgeS000G038082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082F02LogP0 := by
  have hBridge1 : q11EdgeS000G038082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082F02LogP1_exact : (q11EdgeS000G038082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082F02LogP1 := by
  have hBridge1 : q11EdgeS000G038082F02LogP1 = N3.frac (74513806182490955339929) (3709672780007323586025625) := rfl
  have hBridge2 : q11EdgeS000G038082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt4 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge8 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge10 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74513806182490955339929 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1 * 3709672780007323586025625 := rfl
  have hBridge15 : (q11EdgeS000G038082F02LogP0 * (q11EdgeS000G038082F02LogY ^ 2)) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74513806182490955339929 : Int) * 3709672780007323586025625 = (74513806182490955339929 : Int) * 3709672780007323586025625 := rfl
  have hBridge19 : (q11EdgeS000G038082F02LogP0 * (q11EdgeS000G038082F02LogY ^ 2)) = q11EdgeS000G038082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 0 q11EdgeS000G038082F02LogP0 q11EdgeS000G038082F02LogP1 q11EdgeS000G038082F02LogP0_exact hBridge19
theorem q11EdgeS000G038082F02LogP2_exact : (q11EdgeS000G038082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082F02LogP2 := by
  have hBridge1 : q11EdgeS000G038082F02LogP2 = N3.frac (5552307311801827319211215900427960799941725041) (13761672134727264615462552524887274729783156640625) := rfl
  have hBridge2 : q11EdgeS000G038082F02LogP1 = N3.frac (74513806182490955339929) (3709672780007323586025625) := rfl
  have hBridge3 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt4 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge8 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge10 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge9.trans hBridge8
  have hInt11 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13761672134727264615462552524887274729783156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74513806182490955339929 : Int) * (74513806182490955339929 : Int) * (13761672134727264615462552524887274729783156640625 : Int) = (5552307311801827319211215900427960799941725041 : Int) * 3709672780007323586025625 * 3709672780007323586025625 := rfl
  have hBridge15 : (q11EdgeS000G038082F02LogP1 * (q11EdgeS000G038082F02LogY ^ 2)) = N3.frac (5552307311801827319211215900427960799941725041) (13761672134727264615462552524887274729783156640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13761672134727264615462552524887274729783156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13761672134727264615462552524887274729783156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5552307311801827319211215900427960799941725041 : Int) * 13761672134727264615462552524887274729783156640625 = (5552307311801827319211215900427960799941725041 : Int) * 13761672134727264615462552524887274729783156640625 := rfl
  have hBridge19 : (q11EdgeS000G038082F02LogP1 * (q11EdgeS000G038082F02LogY ^ 2)) = q11EdgeS000G038082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 1 q11EdgeS000G038082F02LogP1 q11EdgeS000G038082F02LogP2 q11EdgeS000G038082F02LogP1_exact hBridge19
theorem q11EdgeS000G038082F02LogP3_exact : (q11EdgeS000G038082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082F02LogP3 := by
  have hBridge1 : q11EdgeS000G038082F02LogP3 = N3.frac (413723550897228736980793125050032383194895395910921679842894806462089) (51051300525583011057573719768303078722425188497442234811459781670166015625) := rfl
  have hBridge2 : q11EdgeS000G038082F02LogP2 = N3.frac (5552307311801827319211215900427960799941725041) (13761672134727264615462552524887274729783156640625) := rfl
  have hBridge3 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt4 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge8 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge10 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge9.trans hBridge8
  have hInt11 : (13761672134727264615462552524887274729783156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51051300525583011057573719768303078722425188497442234811459781670166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5552307311801827319211215900427960799941725041 : Int) * (74513806182490955339929 : Int) * (51051300525583011057573719768303078722425188497442234811459781670166015625 : Int) = (413723550897228736980793125050032383194895395910921679842894806462089 : Int) * 13761672134727264615462552524887274729783156640625 * 3709672780007323586025625 := rfl
  have hBridge15 : (q11EdgeS000G038082F02LogP2 * (q11EdgeS000G038082F02LogY ^ 2)) = N3.frac (413723550897228736980793125050032383194895395910921679842894806462089) (51051300525583011057573719768303078722425188497442234811459781670166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51051300525583011057573719768303078722425188497442234811459781670166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51051300525583011057573719768303078722425188497442234811459781670166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (413723550897228736980793125050032383194895395910921679842894806462089 : Int) * 51051300525583011057573719768303078722425188497442234811459781670166015625 = (413723550897228736980793125050032383194895395910921679842894806462089 : Int) * 51051300525583011057573719768303078722425188497442234811459781670166015625 := rfl
  have hBridge19 : (q11EdgeS000G038082F02LogP2 * (q11EdgeS000G038082F02LogY ^ 2)) = q11EdgeS000G038082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 2 q11EdgeS000G038082F02LogP2 q11EdgeS000G038082F02LogP3 q11EdgeS000G038082F02LogP2_exact hBridge19
theorem q11EdgeS000G038082F02LogP4_exact : (q11EdgeS000G038082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082F02LogP4 := by
  have hBridge1 : q11EdgeS000G038082F02LogP4 = N3.frac (30828116484688034094874856644124674676060954316494481244952363408461465003856181570846451681) (189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625) := rfl
  have hBridge2 : q11EdgeS000G038082F02LogP3 = N3.frac (413723550897228736980793125050032383194895395910921679842894806462089) (51051300525583011057573719768303078722425188497442234811459781670166015625) := rfl
  have hBridge3 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt4 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge8 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge10 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge9.trans hBridge8
  have hInt11 : (51051300525583011057573719768303078722425188497442234811459781670166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (413723550897228736980793125050032383194895395910921679842894806462089 : Int) * (74513806182490955339929 : Int) * (189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625 : Int) = (30828116484688034094874856644124674676060954316494481244952363408461465003856181570846451681 : Int) * 51051300525583011057573719768303078722425188497442234811459781670166015625 * 3709672780007323586025625 := rfl
  have hBridge15 : (q11EdgeS000G038082F02LogP3 * (q11EdgeS000G038082F02LogY ^ 2)) = N3.frac (30828116484688034094874856644124674676060954316494481244952363408461465003856181570846451681) (189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30828116484688034094874856644124674676060954316494481244952363408461465003856181570846451681 : Int) * 189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625 = (30828116484688034094874856644124674676060954316494481244952363408461465003856181570846451681 : Int) * 189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625 := rfl
  have hBridge19 : (q11EdgeS000G038082F02LogP3 * (q11EdgeS000G038082F02LogY ^ 2)) = q11EdgeS000G038082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 3 q11EdgeS000G038082F02LogP3 q11EdgeS000G038082F02LogP4 q11EdgeS000G038082F02LogP3_exact hBridge19
theorem q11EdgeS000G038082F02LogP5_exact : (q11EdgeS000G038082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082F02LogP5 := by
  have hBridge1 : q11EdgeS000G038082F02LogP5 = N3.frac (2297120296711298571688223689827908984936240958993468104944193160732194604805728535798518351159404956823308828470649) (702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625) := rfl
  have hBridge2 : q11EdgeS000G038082F02LogP4 = N3.frac (30828116484688034094874856644124674676060954316494481244952363408461465003856181570846451681) (189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625) := rfl
  have hBridge3 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt4 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge8 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge10 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge9.trans hBridge8
  have hInt11 : (189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30828116484688034094874856644124674676060954316494481244952363408461465003856181570846451681 : Int) * (74513806182490955339929 : Int) * (702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625 : Int) = (2297120296711298571688223689827908984936240958993468104944193160732194604805728535798518351159404956823308828470649 : Int) * 189383619943728868341839383025408994673191291595481775491230158568478683008763528855005035400390625 * 3709672780007323586025625 := rfl
  have hBridge15 : (q11EdgeS000G038082F02LogP4 * (q11EdgeS000G038082F02LogY ^ 2)) = N3.frac (2297120296711298571688223689827908984936240958993468104944193160732194604805728535798518351159404956823308828470649) (702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2297120296711298571688223689827908984936240958993468104944193160732194604805728535798518351159404956823308828470649 : Int) * 702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625 = (2297120296711298571688223689827908984936240958993468104944193160732194604805728535798518351159404956823308828470649 : Int) * 702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625 := rfl
  have hBridge19 : (q11EdgeS000G038082F02LogP4 * (q11EdgeS000G038082F02LogY ^ 2)) = q11EdgeS000G038082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 4 q11EdgeS000G038082F02LogP4 q11EdgeS000G038082F02LogP5 q11EdgeS000G038082F02LogP4_exact hBridge19
theorem q11EdgeS000G038082F02LogP6_exact : (q11EdgeS000G038082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082F02LogP6 := by
  have hBridge1 : q11EdgeS000G038082F02LogP6 = N3.frac (171167176567011817256439433486735899074921068161299737696224536188322217788802053416534021291361572961730122716433978215624472232994243921) (2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625) := rfl
  have hBridge2 : q11EdgeS000G038082F02LogP5 = N3.frac (2297120296711298571688223689827908984936240958993468104944193160732194604805728535798518351159404956823308828470649) (702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625) := rfl
  have hBridge3 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hInt4 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge8 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge10 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge9.trans hBridge8
  have hInt11 : (702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2297120296711298571688223689827908984936240958993468104944193160732194604805728535798518351159404956823308828470649 : Int) * (74513806182490955339929 : Int) * (2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625 : Int) = (171167176567011817256439433486735899074921068161299737696224536188322217788802053416534021291361572961730122716433978215624472232994243921 : Int) * 702551259884503081820427463130395986277335887312490277332838762797946073176891227787655431297098179263784809207916259765625 * 3709672780007323586025625 := rfl
  have hBridge15 : (q11EdgeS000G038082F02LogP5 * (q11EdgeS000G038082F02LogY ^ 2)) = N3.frac (171167176567011817256439433486735899074921068161299737696224536188322217788802053416534021291361572961730122716433978215624472232994243921) (2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171167176567011817256439433486735899074921068161299737696224536188322217788802053416534021291361572961730122716433978215624472232994243921 : Int) * 2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625 = (171167176567011817256439433486735899074921068161299737696224536188322217788802053416534021291361572961730122716433978215624472232994243921 : Int) * 2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625 := rfl
  have hBridge19 : (q11EdgeS000G038082F02LogP5 * (q11EdgeS000G038082F02LogY ^ 2)) = q11EdgeS000G038082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02LogY ^ 2) 5 q11EdgeS000G038082F02LogP5 q11EdgeS000G038082F02LogP6 q11EdgeS000G038082F02LogP5_exact hBridge19
def q11EdgeS000G038082F02LogPositive : QI := ⟨((3496845189703 : Rat) / 1099511627776), ((3496845189747 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082F02LogPositive_exact : logPos q11EdgeS000G038082F02LogArgument q11EdgeS000G038082F02LogK = q11EdgeS000G038082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082F02LogArgument q11EdgeS000G038082F02LogK q11EdgeS000G038082F02LogDown q11EdgeS000G038082F02LogUp q11EdgeS000G038082F02LogY q11EdgeS000G038082F02LogH0 q11EdgeS000G038082F02LogP6 q11EdgeS000G038082F02LogPositive
    q11EdgeS000G038082F02LogDown_exact q11EdgeS000G038082F02LogUp_exact q11EdgeS000G038082F02LogY_exact q11EdgeS000G038082F02LogH0_exact q11EdgeS000G038082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F02LogDown = N3.frac (826539456699) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082F02LogUp = N3.frac (206634864175) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G038082F02LogY = N3.frac (-272972171077) (1926051084475) := rfl
  have hBridge7 : q11EdgeS000G038082F02LogH0 = N3.frac (70023954803228056950696274578806769896548144510679895054704976504331585858949231733182625742299662334990750405610040456067716) (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875) := rfl
  have hBridge8 : q11EdgeS000G038082F02LogP6 = N3.frac (171167176567011817256439433486735899074921068161299737696224536188322217788802053416534021291361572961730122716433978215624472232994243921) (2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826539456699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826539456698 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926051084475 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926051084474 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272972171077 : Int) * 1 < (0 : Int) * 1926051084475 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272972171076 rfl
  have hBridge16 : q11EdgeS000G038082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G038082F02LogY) = N3.frac (272972171077) (1926051084475) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272972171077) (1926051084475))
  have hInt18 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272972171077 : Int) * (70023954803228056950696274578806769896548144510679895054704976504331585858949231733182625742299662334990750405610040456067716 : Int) * (133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625 : Int) = (-19114590970034885033791762418592607710726313695136230766457333120103667086623803676128044931811087542306428402932791103922607674648650132 : Int) * 1926051084475 * 69552574728565805100222318849909202641456252843936537455951037516996661244512231550977887698412719747114696111583709716796875 := rfl
  have hBridge22 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogH0) = N3.frac (-19114590970034885033791762418592607710726313695136230766457333120103667086623803676128044931811087542306428402932791103922607674648650132) (133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-19114590970034885033791762418592607710726313695136230766457333120103667086623803676128044931811087542306428402932791103922607674648650132 : Int) * (133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625 : Int) = (-38229181940069770067583524837185215421452627390272461532914666240207334173247607352256089863622175084612856805865582207845215349297300264 : Int) * 1 * 133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogH0)) = N3.frac (-38229181940069770067583524837185215421452627390272461532914666240207334173247607352256089863622175084612856805865582207845215349297300264) (133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5019742297751912170962842056951015107162203179472742387771935226480912052735518769283103026858493899667835840833813718783213747817048976499943435192108154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272972171077 : Int) * (171167176567011817256439433486735899074921068161299737696224536188322217788802053416534021291361572961730122716433978215624472232994243921 : Int) * (5019742297751912170962842056951015107162203179472742387771935226480912052735518769283103026858493899667835840833813718783213747817048976499943435192108154296875 : Int) = (46723875804617415334805445817630234452596759858397889829089029949403669923844926780107017200336311756773212632054619860851134628772740955559479272917 : Int) * 1926051084475 * 2606235285353392221044527992360800909468932210042565822206259022013010646232339864731615597746511530603953006989370194951310494532644748687744140625 := rfl
  have hBridge32 : ((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) = N3.frac (46723875804617415334805445817630234452596759858397889829089029949403669923844926780107017200336311756773212632054619860851134628772740955559479272917) (5019742297751912170962842056951015107162203179472742387771935226480912052735518769283103026858493899667835840833813718783213747817048976499943435192108154296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926051084475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272972171077 : Int) * (-272972171077 : Int) * (3709672780007323586025625 : Int) = (74513806182490955339929 : Int) * 1926051084475 * 1926051084475 := rfl
  have hBridge37 : (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) = N3.frac (74513806182490955339929) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G038082F02LogY ^ 2) = (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogY) := pow_two q11EdgeS000G038082F02LogY
  have hBridge39 : (q11EdgeS000G038082F02LogY ^ 2) = N3.frac (74513806182490955339929) (3709672780007323586025625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3709672780007323586025625 - (74513806182490955339929 : Int) * 1) * (3709672780007323586025625 : Int) = (3635158973824832630685696 : Int) * 1 * 3709672780007323586025625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2)) = N3.frac (3635158973824832630685696) (3709672780007323586025625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5019742297751912170962842056951015107162203179472742387771935226480912052735518769283103026858493899667835840833813718783213747817048976499943435192108154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3709672780007323586025625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4918913969529389169304026415891265807892313576159326784699577489335349898525064329069159284243829829506428491819775255671298257679768616960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3635158973824832630685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (46723875804617415334805445817630234452596759858397889829089029949403669923844926780107017200336311756773212632054619860851134628772740955559479272917 : Int) * 3709672780007323586025625 * (4918913969529389169304026415891265807892313576159326784699577489335349898525064329069159284243829829506428491819775255671298257679768616960000000000000000000000 : Int) = (46723875804617415334805445817630234452596759858397889829089029949403669923844926780107017200336311756773212632054619860851134628772740955559479272917 : Int) * 5019742297751912170962842056951015107162203179472742387771935226480912052735518769283103026858493899667835840833813718783213747817048976499943435192108154296875 * (3635158973824832630685696 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) / ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2))) = N3.frac (46723875804617415334805445817630234452596759858397889829089029949403669923844926780107017200336311756773212632054619860851134628772740955559479272917) (4918913969529389169304026415891265807892313576159326784699577489335349898525064329069159284243829829506428491819775255671298257679768616960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4918913969529389169304026415891265807892313576159326784699577489335349898525064329069159284243829829506428491819775255671298257679768616960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2459456984764694584652013207945632903946156788079663392349788744667674949262532164534579642121914914753214245909887627835649128839884308480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (46723875804617415334805445817630234452596759858397889829089029949403669923844926780107017200336311756773212632054619860851134628772740955559479272917 : Int) * (2459456984764694584652013207945632903946156788079663392349788744667674949262532164534579642121914914753214245909887627835649128839884308480000000000000000000000 : Int) = (46723875804617415334805445817630234452596759858397889829089029949403669923844926780107017200336311756773212632054619860851134628772740955559479272917 : Int) * 1 * 4918913969529389169304026415891265807892313576159326784699577489335349898525064329069159284243829829506428491819775255671298257679768616960000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) / ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2)))) = N3.frac (46723875804617415334805445817630234452596759858397889829089029949403669923844926780107017200336311756773212632054619860851134628772740955559479272917) (2459456984764694584652013207945632903946156788079663392349788744667674949262532164534579642121914914753214245909887627835649128839884308480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G038082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G038082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G038082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G038082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((206634864175 : Int) * 1099511627776 - (826539456699 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G038082F02LogUp - q11EdgeS000G038082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826539456699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826539456699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826539456699 : Int) = (1 : Int) * 1099511627776 * (826539456699 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G038082F02LogUp - q11EdgeS000G038082F02LogDown) / q11EdgeS000G038082F02LogDown) = N3.frac (1) (826539456699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2459456984764694584652013207945632903946156788079663392349788744667674949262532164534579642121914914753214245909887627835649128839884308480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-38229181940069770067583524837185215421452627390272461532914666240207334173247607352256089863622175084612856805865582207845215349297300264 : Int) * 2459456984764694584652013207945632903946156788079663392349788744667674949262532164534579642121914914753214245909887627835649128839884308480000000000000000000000 - (46723875804617415334805445817630234452596759858397889829089029949403669923844926780107017200336311756773212632054619860851134628772740955559479272917 : Int) * 133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625) * (491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000 : Int) = (-140372882626947653560734508023305005824757411367414699446961330976078377408109480036272424435282428134358042599328739872402732690804966487797742620209447290769 : Int) * 133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625 * 2459456984764694584652013207945632903946156788079663392349788744667674949262532164534579642121914914753214245909887627835649128839884308480000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) / ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2))))) = N3.frac (-140372882626947653560734508023305005824757411367414699446961330976078377408109480036272424435282428134358042599328739872402732690804966487797742620209447290769) (491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G038082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-140372882626947653560734508023305005824757411367414699446961330976078377408109480036272424435282428134358042599328739872402732690804966487797742620209447290769 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000) * (491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000 : Int) = (1564392792071164763683948492527439869855820217441888599318790326460570880157383027772955815822162062730757581266972132600071318902150206932659861142107229665391 : Int) * 491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) / ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2))))) + ((q11EdgeS000G038082F02LogK : Rat) * L2.lo)) = N3.frac (1564392792071164763683948492527439869855820217441888599318790326460570880157383027772955815822162062730757581266972132600071318902150206932659861142107229665391) (491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2459456984764694584652013207945632903946156788079663392349788744667674949262532164534579642121914914753214245909887627835649128839884308480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (819818994921564861550671069315210967982052262693221130783262914889224983087510721511526547373971638251071415303295875945216376279961436160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-38229181940069770067583524837185215421452627390272461532914666240207334173247607352256089863622175084612856805865582207845215349297300264 : Int) * 2459456984764694584652013207945632903946156788079663392349788744667674949262532164534579642121914914753214245909887627835649128839884308480000000000000000000000 + (46723875804617415334805445817630234452596759858397889829089029949403669923844926780107017200336311756773212632054619860851134628772740955559479272917 : Int) * 133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625) * (819818994921564861550671069315210967982052262693221130783262914889224983087510721511526547373971638251071415303295875945216376279961436160000000000000000000000 : Int) = (-233954804347096838731479236482304712496175529310626659172670291740737942380580020111224089538732702090372529827699091365968141244107521060481077063309425969337 : Int) * 133961811983982647674684683284466854502859350383333770895110953352112830634946986721163271848272580605064508197925869709780216217041015625 * 2459456984764694584652013207945632903946156788079663392349788744667674949262532164534579642121914914753214245909887627835649128839884308480000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) / ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2))))) = N3.frac (-233954804347096838731479236482304712496175529310626659172670291740737942380580020111224089538732702090372529827699091365968141244107521060481077063309425969337) (819818994921564861550671069315210967982052262693221130783262914889224983087510721511526547373971638251071415303295875945216376279961436160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (819818994921564861550671069315210967982052262693221130783262914889224983087510721511526547373971638251071415303295875945216376279961436160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826539456699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-233954804347096838731479236482304712496175529310626659172670291740737942380580020111224089538732702090372529827699091365968141244107521060481077063309425969337 : Int) * 826539456699 + (1 : Int) * 819818994921564861550671069315210967982052262693221130783262914889224983087510721511526547373971638251071415303295875945216376279961436160000000000000000000000) * (223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000 : Int) = (-63805855730755900792782985110446499445833658279848120197530169108321742418063956298285641387512495453374032136305771209271042434083353423767566471811661628001 : Int) * 819818994921564861550671069315210967982052262693221130783262914889224983087510721511526547373971638251071415303295875945216376279961436160000000000000000000000 * 826539456699 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) / ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2))))) + ((q11EdgeS000G038082F02LogUp - q11EdgeS000G038082F02LogDown) / q11EdgeS000G038082F02LogDown)) = N3.frac (-63805855730755900792782985110446499445833658279848120197530169108321742418063956298285641387512495453374032136305771209271042434083353423767566471811661628001) (223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G038082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-63805855730755900792782985110446499445833658279848120197530169108321742418063956298285641387512495453374032136305771209271042434083353423767566471811661628001 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000) * (223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000 : Int) = (711087632768386107046827222860239668856543451727992303288696110084736858017318905771667047342808878651012424003886404875832260219946219780002093933259502583199 : Int) * 223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) / ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2))))) + ((q11EdgeS000G038082F02LogUp - q11EdgeS000G038082F02LogDown) / q11EdgeS000G038082F02LogDown)) + ((q11EdgeS000G038082F02LogK : Rat) * L2.hi)) = N3.frac (711087632768386107046827222860239668856543451727992303288696110084736858017318905771667047342808878651012424003886404875832260219946219780002093933259502583199) (223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496845189703 : Int) * 491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000 ≤ (1564392792071164763683948492527439869855820217441888599318790326460570880157383027772955815822162062730757581266972132600071318902150206932659861142107229665391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34512613567393745885127869134999525098859665103488234022725594893194562545793733717583422003383166948515181461902810943984691120369625408450544131934221500416 rfl
  have hInt115 : (1564392792071164763683948492527439869855820217441888599318790326460570880157383027772955815822162062730757581266972132600071318902150206932659861142107229665391 : Int) * 1099511627776 < ((3496845189703 : Int)+1) * 491891396952938916930402641589126580789231357615932678469957748933534989852506432906915928424382982950642849181977525567129825767976861696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457378783385545171045274772454127055690371692512444444447232154040340427306712699189332506420999816002127667720074714623145134647607236287549455868065778499583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) / ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2))))) + ((q11EdgeS000G038082F02LogK : Rat) * L2.lo))) = N3.frac (3496845189703) 1099511627776 := root129_rdn_cert (3496845189703 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496845189747 : Int)-1) * 223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000 < (711087632768386107046827222860239668856543451727992303288696110084736858017318905771667047342808878651012424003886404875832260219946219780002093933259502583199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39501567047349016060287140158064531055184083789459182554588990646996115182047474613597094997117664898881250087610757058566662630351199966609990673209359335423 rfl
  have hInt119 : (711087632768386107046827222860239668856543451727992303288696110084736858017318905771667047342808878651012424003886404875832260219946219780002093933259502583199 : Int) * 1099511627776 ≤ (3496845189747 : Int) * 223586998614972234968364837085966627631468798916333035668162613151606813569321105866779967465628628613928567809989784348695375349080391680000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184085431567623218908077696927902096576284715126873853113573622504610698387273631253182872468510963715047317722379027290128712718729191713390009326790640664576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) / ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2))))) + ((q11EdgeS000G038082F02LogUp - q11EdgeS000G038082F02LogDown) / q11EdgeS000G038082F02LogDown)) + ((q11EdgeS000G038082F02LogK : Rat) * L2.hi))) = N3.frac (3496845189747) 1099511627776 := root129_rup_cert (3496845189747 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G038082F02LogPositive.lo = N3.frac (3496845189703) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G038082F02LogPositive.hi = N3.frac (3496845189747) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496845189703 : Int) * 1099511627776 = (3496845189703 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) / ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2))))) + ((q11EdgeS000G038082F02LogK : Rat) * L2.lo))) = q11EdgeS000G038082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496845189747 : Int) * 1099511627776 = (3496845189747 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G038082F02LogY * q11EdgeS000G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F02LogY) * q11EdgeS000G038082F02LogP6) / ((1 : Rat) - (q11EdgeS000G038082F02LogY ^ 2))))) + ((q11EdgeS000G038082F02LogUp - q11EdgeS000G038082F02LogDown) / q11EdgeS000G038082F02LogDown)) + ((q11EdgeS000G038082F02LogK : Rat) * L2.hi))) = q11EdgeS000G038082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G038082F02LogValue : QI := ⟨((3496845189703 : Rat) / 1099511627776), ((3496845189747 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082F02LogValue_exact : logI q11EdgeS000G038082F02LogArgument = q11EdgeS000G038082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082F02LogArgument q11EdgeS000G038082F02LogK q11EdgeS000G038082F02LogPositive q11EdgeS000G038082F02LogValue q11EdgeS000G038082F02LogK_exact q11EdgeS000G038082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F02LogArgument = N3.frac (2353267401115604176749916913931013183352681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (2353267401115604176749916913931013183352681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2353267401115604176749916913931013183352680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082F02LogPositive.lo = N3.frac (3496845189703) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G038082F02LogPositive.hi = N3.frac (3496845189747) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G038082F02LogValue.lo = N3.frac (3496845189703) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G038082F02LogValue.hi = N3.frac (3496845189747) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496845189703 : Int) * 1099511627776 = (3496845189703 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G038082F02LogPositive.lo = q11EdgeS000G038082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496845189747 : Int) * 1099511627776 = (3496845189747 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G038082F02LogPositive.hi = q11EdgeS000G038082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082F02AtanMagnitude : Rat := ((1533890670522166825709 : Rat) / 21137928012500000000)
def q11EdgeS000G038082F02AtanReduced : Rat := ((21137928012500000000 : Rat) / 1533890670522166825709)
def q11EdgeS000G038082F02AtanRatio : Rat := ((21137928012500000000 : Rat) / 1533890670522166825709)
def q11EdgeS000G038082F02AtanDown : Rat := ((15151925807 : Rat) / 1099511627776)
def q11EdgeS000G038082F02AtanUp : Rat := ((946995363 : Rat) / 68719476736)
def q11EdgeS000G038082F02AtanIndex : Nat := 0
theorem q11EdgeS000G038082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082F02AtanArgument = q11EdgeS000G038082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082F02AtanArgument = N3.frac (1533890670522166825709) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (1533890670522166825709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533890670522166825709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082F02AtanMagnitude = N3.frac (1533890670522166825709) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1533890670522166825709 : Int) * 21137928012500000000 = (1533890670522166825709 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082F02AtanArgument = q11EdgeS000G038082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082F02AtanMagnitude = q11EdgeS000G038082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G038082F02AtanMagnitude = N3.frac (1533890670522166825709) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (1533890670522166825709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1512752742509666825708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1533890670522166825709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1533890670522166825709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (1533890670522166825709 : Int) = (21137928012500000000 : Int) * 1 * (1533890670522166825709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082F02AtanMagnitude) = N3.frac (21137928012500000000) (1533890670522166825709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082F02AtanReduced = N3.frac (21137928012500000000) (1533890670522166825709) := rfl
  have hInt14 : (1533890670522166825709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1533890670522166825709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 1533890670522166825709 = (21137928012500000000 : Int) * 1533890670522166825709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082F02AtanMagnitude) = q11EdgeS000G038082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082F02AtanIndex_exact : atIdx q11EdgeS000G038082F02AtanReduced = q11EdgeS000G038082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G038082F02AtanReduced = N3.frac (21137928012500000000) (1533890670522166825709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1533890670522166825709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1533890670522166825708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21137928012500000000 : Int) * 8 < (1 : Int) * 1533890670522166825709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364787246422166825708 rfl
  have hBridge13 : q11EdgeS000G038082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082F02AtanIndex]
theorem q11EdgeS000G038082F02AtanRatio_exact : (q11EdgeS000G038082F02AtanReduced - (q11EdgeS000G038082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082F02AtanReduced * ((q11EdgeS000G038082F02AtanIndex : Rat) / 4)) = q11EdgeS000G038082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G038082F02AtanReduced = N3.frac (21137928012500000000) (1533890670522166825709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1533890670522166825709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1533890670522166825709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 1 - (0 : Int) * 1533890670522166825709) * (1533890670522166825709 : Int) = (21137928012500000000 : Int) * 1533890670522166825709 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082F02AtanReduced - ((q11EdgeS000G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (21137928012500000000) (1533890670522166825709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1533890670522166825709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1533890670522166825709 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082F02AtanReduced * ((q11EdgeS000G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082F02AtanReduced * ((q11EdgeS000G038082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1533890670522166825709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1533890670522166825709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21137928012500000000 : Int) * 1 * (1533890670522166825709 : Int) = (21137928012500000000 : Int) * 1533890670522166825709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082F02AtanReduced - ((q11EdgeS000G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082F02AtanReduced * ((q11EdgeS000G038082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21137928012500000000) (1533890670522166825709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082F02AtanRatio = N3.frac (21137928012500000000) (1533890670522166825709) := rfl
  have hInt35 : (1533890670522166825709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1533890670522166825709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21137928012500000000 : Int) * 1533890670522166825709 = (21137928012500000000 : Int) * 1533890670522166825709 := rfl
  have hBridge38 : ((q11EdgeS000G038082F02AtanReduced - ((q11EdgeS000G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082F02AtanReduced * ((q11EdgeS000G038082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082F02AtanDown_exact : rdn q11EdgeS000G038082F02AtanRatio = q11EdgeS000G038082F02AtanDown := by
  have hBridge1 : q11EdgeS000G038082F02AtanRatio = N3.frac (21137928012500000000) (1533890670522166825709) := rfl
  have hInt2 : 0 < (1533890670522166825709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15151925807 : Int) * 1533890670522166825709 ≤ (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1034429783180531827837 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 < ((15151925807 : Int)+1) * 1533890670522166825709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499460887341634997871 rfl
  have hBridge5 : (rdn q11EdgeS000G038082F02AtanRatio) = N3.frac (15151925807) 1099511627776 := root129_rdn_cert (15151925807 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15151925807 : Int) * 1099511627776 = (15151925807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082F02AtanRatio) = q11EdgeS000G038082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082F02AtanUp_exact : rup q11EdgeS000G038082F02AtanRatio = q11EdgeS000G038082F02AtanUp := by
  have hBridge1 : q11EdgeS000G038082F02AtanRatio = N3.frac (21137928012500000000) (1533890670522166825709) := rfl
  have hInt2 : 0 < (1533890670522166825709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15151925808 : Int)-1) * 1533890670522166825709 < (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034429783180531827836 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 ≤ (15151925808 : Int) * 1533890670522166825709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499460887341634997872 rfl
  have hBridge5 : (rup q11EdgeS000G038082F02AtanRatio) = N3.frac (15151925808) 1099511627776 := root129_rup_cert (15151925808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082F02AtanUp = N3.frac (946995363) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15151925808 : Int) * 68719476736 = (946995363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082F02AtanRatio) = q11EdgeS000G038082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082F02AtanH0 : Rat := ((8946929501198854752100435321327133006078190791347126185193835911526618365221662041705065409069800063385520844523889896735333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G038082F02AtanH1 : Rat := ((2466783960070972800722426775280588104435724822196087103265473218685160473768766386117557251930541243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G038082F02AtanH2 : Rat := ((1224258951685297174186090565781735795955017724066905180620595248156765362213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G038082F02AtanH3 : Rat := ((144667294357068138722997305153733347943863400170239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G038082F02AtanH4 : Rat := ((13296117788059973428356695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G038082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082F02AtanP1 : Rat := ((229580855660832601249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G038082F02AtanP2 : Rat := ((52707369285960052649938702663519836360001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G038082F02AtanP3 : Rat := ((12100602940302196333450572382041649822523295620945272446241249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G038082F02AtanP4 : Rat := ((2778066777046565110332645768890560551058038131752000190505482560606505089272720001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G038082F02AtanP5 : Rat := ((637790947757281887562445497495596283881598358667653069472718036102112349678684439260029378834459881249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G038082F02AtanP6 : Rat := ((146424591518850159282109755645582951622162877149330946615115069675779393180968945462325639442358358127681674980708309080001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G038082F02AtanH6_exact : hsum (-q11EdgeS000G038082F02AtanDown ^ 2) 6 0 = q11EdgeS000G038082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge8 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (-229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082F02AtanH5_exact : hsum (-q11EdgeS000G038082F02AtanDown ^ 2) 5 1 = q11EdgeS000G038082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge8 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (-229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-229580855660832601249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH6)) = q11EdgeS000G038082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F02AtanDown ^ 2) 5 0 q11EdgeS000G038082F02AtanH6 q11EdgeS000G038082F02AtanH5 q11EdgeS000G038082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a5f34e4cb5364ee : q11EdgeS000G038082F02AtanH4 = N3.frac (13296117788059973428356695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanH4_exact : hsum (-q11EdgeS000G038082F02AtanDown ^ 2) 4 2 = q11EdgeS000G038082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge8 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (-229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F02AtanH4 = N3.frac (13296117788059973428356695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a5f34e4cb5364ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-229580855660832601249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-229580855660832601249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH5) = N3.frac (-229580855660832601249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-229580855660832601249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296117788059973428356695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH5)) = N3.frac (13296117788059973428356695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296117788059973428356695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296117788059973428356695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH5)) = q11EdgeS000G038082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F02AtanDown ^ 2) 4 1 q11EdgeS000G038082F02AtanH5 q11EdgeS000G038082F02AtanH4 q11EdgeS000G038082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_31afbe24014ee7de : q11EdgeS000G038082F02AtanH3 = N3.frac (144667294357068138722997305153733347943863400170239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanH3_exact : hsum (-q11EdgeS000G038082F02AtanDown ^ 2) 3 3 = q11EdgeS000G038082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge8 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (-229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F02AtanH3 = N3.frac (144667294357068138722997305153733347943863400170239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_31afbe24014ee7de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F02AtanH4 = N3.frac (13296117788059973428356695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a5f34e4cb5364ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-229580855660832601249 : Int) * (13296117788059973428356695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3052534098750025595356183596953000296274512055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH4) = N3.frac (-3052534098750025595356183596953000296274512055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3052534098750025595356183596953000296274512055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144667294357068138722997305153733347943863400170239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH4)) = N3.frac (144667294357068138722997305153733347943863400170239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144667294357068138722997305153733347943863400170239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144667294357068138722997305153733347943863400170239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH4)) = q11EdgeS000G038082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F02AtanDown ^ 2) 3 2 q11EdgeS000G038082F02AtanH4 q11EdgeS000G038082F02AtanH3 q11EdgeS000G038082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d88c63f6e6f49871 : q11EdgeS000G038082F02AtanH2 = N3.frac (1224258951685297174186090565781735795955017724066905180620595248156765362213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanH2_exact : hsum (-q11EdgeS000G038082F02AtanDown ^ 2) 2 4 = q11EdgeS000G038082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge8 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (-229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F02AtanH2 = N3.frac (1224258951685297174186090565781735795955017724066905180620595248156765362213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d88c63f6e6f49871
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F02AtanH3 = N3.frac (144667294357068138722997305153733347943863400170239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_31afbe24014ee7de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-229580855660832601249 : Int) * (144667294357068138722997305153733347943863400170239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-33212841224633243026920446621347102685723293579751471535569867804028511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH3) = N3.frac (-33212841224633243026920446621347102685723293579751471535569867804028511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-33212841224633243026920446621347102685723293579751471535569867804028511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224258951685297174186090565781735795955017724066905180620595248156765362213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH3)) = N3.frac (1224258951685297174186090565781735795955017724066905180620595248156765362213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224258951685297174186090565781735795955017724066905180620595248156765362213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224258951685297174186090565781735795955017724066905180620595248156765362213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH3)) = q11EdgeS000G038082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F02AtanDown ^ 2) 2 3 q11EdgeS000G038082F02AtanH3 q11EdgeS000G038082F02AtanH2 q11EdgeS000G038082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_237e23ed00857e2b : q11EdgeS000G038082F02AtanH1 = N3.frac (2466783960070972800722426775280588104435724822196087103265473218685160473768766386117557251930541243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanH1_exact : hsum (-q11EdgeS000G038082F02AtanDown ^ 2) 1 5 = q11EdgeS000G038082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge8 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (-229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F02AtanH1 = N3.frac (2466783960070972800722426775280588104435724822196087103265473218685160473768766386117557251930541243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_237e23ed00857e2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F02AtanH2 = N3.frac (1224258951685297174186090565781735795955017724066905180620595248156765362213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d88c63f6e6f49871
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-229580855660832601249 : Int) * (1224258951685297174186090565781735795955017724066905180620595248156765362213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-281066417678344443823295345244587930398901125846846023359838349503309507873449158963958481204037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH2) = N3.frac (-281066417678344443823295345244587930398901125846846023359838349503309507873449158963958481204037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-281066417678344443823295345244587930398901125846846023359838349503309507873449158963958481204037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466783960070972800722426775280588104435724822196087103265473218685160473768766386117557251930541243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH2)) = N3.frac (2466783960070972800722426775280588104435724822196087103265473218685160473768766386117557251930541243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466783960070972800722426775280588104435724822196087103265473218685160473768766386117557251930541243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466783960070972800722426775280588104435724822196087103265473218685160473768766386117557251930541243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH2)) = q11EdgeS000G038082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F02AtanDown ^ 2) 1 4 q11EdgeS000G038082F02AtanH2 q11EdgeS000G038082F02AtanH1 q11EdgeS000G038082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d7388bb0bdc75d0d : q11EdgeS000G038082F02AtanH0 = N3.frac (8946929501198854752100435321327133006078190791347126185193835911526618365221662041705065409069800063385520844523889896735333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanH0_exact : hsum (-q11EdgeS000G038082F02AtanDown ^ 2) 0 6 = q11EdgeS000G038082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge8 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (-229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F02AtanH0 = N3.frac (8946929501198854752100435321327133006078190791347126185193835911526618365221662041705065409069800063385520844523889896735333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7388bb0bdc75d0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F02AtanH1 = N3.frac (2466783960070972800722426775280588104435724822196087103265473218685160473768766386117557251930541243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_237e23ed00857e2b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-229580855660832601249 : Int) * (2466783960070972800722426775280588104435724822196087103265473218685160473768766386117557251930541243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-566326372283511057324609663303138474239780806133286764398758886725645066692697686655740045877522539883646361680167812507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH1) = N3.frac (-566326372283511057324609663303138474239780806133286764398758886725645066692697686655740045877522539883646361680167812507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-566326372283511057324609663303138474239780806133286764398758886725645066692697686655740045877522539883646361680167812507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946929501198854752100435321327133006078190791347126185193835911526618365221662041705065409069800063385520844523889896735333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH1)) = N3.frac (8946929501198854752100435321327133006078190791347126185193835911526618365221662041705065409069800063385520844523889896735333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946929501198854752100435321327133006078190791347126185193835911526618365221662041705065409069800063385520844523889896735333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946929501198854752100435321327133006078190791347126185193835911526618365221662041705065409069800063385520844523889896735333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082F02AtanDown ^ 2)) * q11EdgeS000G038082F02AtanH1)) = q11EdgeS000G038082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F02AtanDown ^ 2) 0 5 q11EdgeS000G038082F02AtanH1 q11EdgeS000G038082F02AtanH0 q11EdgeS000G038082F02AtanH1_exact hBridge33
theorem q11EdgeS000G038082F02AtanP0_exact : (q11EdgeS000G038082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G038082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f2275eadbf67ae7d : q11EdgeS000G038082F02AtanP1 = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanP1_exact : (q11EdgeS000G038082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G038082F02AtanP1 = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2275eadbf67ae7d
  have hBridge2 : q11EdgeS000G038082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge10 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (229580855660832601249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F02AtanP0 * (q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229580855660832601249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (229580855660832601249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F02AtanP0 * (q11EdgeS000G038082F02AtanDown ^ 2)) = q11EdgeS000G038082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02AtanDown ^ 2) 0 q11EdgeS000G038082F02AtanP0 q11EdgeS000G038082F02AtanP1 q11EdgeS000G038082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3f18a0d0a2a151e4 : q11EdgeS000G038082F02AtanP2 = N3.frac (52707369285960052649938702663519836360001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanP2_exact : (q11EdgeS000G038082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G038082F02AtanP2 = N3.frac (52707369285960052649938702663519836360001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f18a0d0a2a151e4
  have hBridge2 : q11EdgeS000G038082F02AtanP1 = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2275eadbf67ae7d
  have hBridge3 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge10 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (229580855660832601249 : Int) * (229580855660832601249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (52707369285960052649938702663519836360001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F02AtanP1 * (q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (52707369285960052649938702663519836360001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52707369285960052649938702663519836360001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (52707369285960052649938702663519836360001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F02AtanP1 * (q11EdgeS000G038082F02AtanDown ^ 2)) = q11EdgeS000G038082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02AtanDown ^ 2) 1 q11EdgeS000G038082F02AtanP1 q11EdgeS000G038082F02AtanP2 q11EdgeS000G038082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_95b44b3df384e7a1 : q11EdgeS000G038082F02AtanP3 = N3.frac (12100602940302196333450572382041649822523295620945272446241249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanP3_exact : (q11EdgeS000G038082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G038082F02AtanP3 = N3.frac (12100602940302196333450572382041649822523295620945272446241249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95b44b3df384e7a1
  have hBridge2 : q11EdgeS000G038082F02AtanP2 = N3.frac (52707369285960052649938702663519836360001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f18a0d0a2a151e4
  have hBridge3 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge10 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52707369285960052649938702663519836360001 : Int) * (229580855660832601249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (12100602940302196333450572382041649822523295620945272446241249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F02AtanP2 * (q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (12100602940302196333450572382041649822523295620945272446241249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12100602940302196333450572382041649822523295620945272446241249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (12100602940302196333450572382041649822523295620945272446241249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F02AtanP2 * (q11EdgeS000G038082F02AtanDown ^ 2)) = q11EdgeS000G038082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02AtanDown ^ 2) 2 q11EdgeS000G038082F02AtanP2 q11EdgeS000G038082F02AtanP3 q11EdgeS000G038082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_74e99c55239aab97 : q11EdgeS000G038082F02AtanP4 = N3.frac (2778066777046565110332645768890560551058038131752000190505482560606505089272720001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanP4_exact : (q11EdgeS000G038082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G038082F02AtanP4 = N3.frac (2778066777046565110332645768890560551058038131752000190505482560606505089272720001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74e99c55239aab97
  have hBridge2 : q11EdgeS000G038082F02AtanP3 = N3.frac (12100602940302196333450572382041649822523295620945272446241249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95b44b3df384e7a1
  have hBridge3 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge10 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12100602940302196333450572382041649822523295620945272446241249 : Int) * (229580855660832601249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2778066777046565110332645768890560551058038131752000190505482560606505089272720001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F02AtanP3 * (q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (2778066777046565110332645768890560551058038131752000190505482560606505089272720001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2778066777046565110332645768890560551058038131752000190505482560606505089272720001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2778066777046565110332645768890560551058038131752000190505482560606505089272720001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F02AtanP3 * (q11EdgeS000G038082F02AtanDown ^ 2)) = q11EdgeS000G038082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02AtanDown ^ 2) 3 q11EdgeS000G038082F02AtanP3 q11EdgeS000G038082F02AtanP4 q11EdgeS000G038082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8336b15eebb235b7 : q11EdgeS000G038082F02AtanP5 = N3.frac (637790947757281887562445497495596283881598358667653069472718036102112349678684439260029378834459881249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanP5_exact : (q11EdgeS000G038082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G038082F02AtanP5 = N3.frac (637790947757281887562445497495596283881598358667653069472718036102112349678684439260029378834459881249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8336b15eebb235b7
  have hBridge2 : q11EdgeS000G038082F02AtanP4 = N3.frac (2778066777046565110332645768890560551058038131752000190505482560606505089272720001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74e99c55239aab97
  have hBridge3 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge10 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2778066777046565110332645768890560551058038131752000190505482560606505089272720001 : Int) * (229580855660832601249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (637790947757281887562445497495596283881598358667653069472718036102112349678684439260029378834459881249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F02AtanP4 * (q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (637790947757281887562445497495596283881598358667653069472718036102112349678684439260029378834459881249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (637790947757281887562445497495596283881598358667653069472718036102112349678684439260029378834459881249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (637790947757281887562445497495596283881598358667653069472718036102112349678684439260029378834459881249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F02AtanP4 * (q11EdgeS000G038082F02AtanDown ^ 2)) = q11EdgeS000G038082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02AtanDown ^ 2) 4 q11EdgeS000G038082F02AtanP4 q11EdgeS000G038082F02AtanP5 q11EdgeS000G038082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3bf6b685da9eb77b : q11EdgeS000G038082F02AtanP6 = N3.frac (146424591518850159282109755645582951622162877149330946615115069675779393180968945462325639442358358127681674980708309080001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanP6_exact : (q11EdgeS000G038082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G038082F02AtanP6 = N3.frac (146424591518850159282109755645582951622162877149330946615115069675779393180968945462325639442358358127681674980708309080001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bf6b685da9eb77b
  have hBridge2 : q11EdgeS000G038082F02AtanP5 = N3.frac (637790947757281887562445497495596283881598358667653069472718036102112349678684439260029378834459881249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8336b15eebb235b7
  have hBridge3 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15151925807 : Int) * (15151925807 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (229580855660832601249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F02AtanDown ^ 2) = (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanDown) := pow_two q11EdgeS000G038082F02AtanDown
  have hBridge10 : (q11EdgeS000G038082F02AtanDown ^ 2) = N3.frac (229580855660832601249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (637790947757281887562445497495596283881598358667653069472718036102112349678684439260029378834459881249 : Int) * (229580855660832601249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (146424591518850159282109755645582951622162877149330946615115069675779393180968945462325639442358358127681674980708309080001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F02AtanP5 * (q11EdgeS000G038082F02AtanDown ^ 2)) = N3.frac (146424591518850159282109755645582951622162877149330946615115069675779393180968945462325639442358358127681674980708309080001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146424591518850159282109755645582951622162877149330946615115069675779393180968945462325639442358358127681674980708309080001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (146424591518850159282109755645582951622162877149330946615115069675779393180968945462325639442358358127681674980708309080001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F02AtanP5 * (q11EdgeS000G038082F02AtanDown ^ 2)) = q11EdgeS000G038082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F02AtanDown ^ 2) 5 q11EdgeS000G038082F02AtanP5 q11EdgeS000G038082F02AtanP6 q11EdgeS000G038082F02AtanP5_exact hBridge19
def q11EdgeS000G038082F02AtanSeries : QI := ⟨((2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273 : Rat) / (45045 * 2 ^ 520)), ((2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G038082F02AtanShifted : QI := ⟨((2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273 : Rat) / (45045 * 2 ^ 520)), ((2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G038082F02AtanPositive : QI := ⟨((4591638222678052536797035886794494432820912436972565745859649528706565849586535951903053109970236359223073857084593333763821431190818211704667988479188132295003613127337405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4591638222680734634503297736609154565039557272465818324753843763417022010310157837189209179816578763527918252446561980976810171329526938300942087384376230595399073118047343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G038082F02AtanValue : QI := ⟨((855978929701 : Rat) / 549755813888), ((427989464851 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_24548920fad85765 : q11EdgeS000G038082F02AtanSeries.lo = N3.frac (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e179687c9d7b743 : q11EdgeS000G038082F02AtanSeries.hi = N3.frac (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanSeries_exact : atser q11EdgeS000G038082F02AtanRatio = q11EdgeS000G038082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082F02AtanRatio q11EdgeS000G038082F02AtanDown q11EdgeS000G038082F02AtanUp q11EdgeS000G038082F02AtanH0 q11EdgeS000G038082F02AtanP6 q11EdgeS000G038082F02AtanSeries
    q11EdgeS000G038082F02AtanDown_exact q11EdgeS000G038082F02AtanUp_exact q11EdgeS000G038082F02AtanH0_exact q11EdgeS000G038082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F02AtanDown = N3.frac (15151925807) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082F02AtanUp = N3.frac (946995363) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G038082F02AtanH0 = N3.frac (8946929501198854752100435321327133006078190791347126185193835911526618365221662041705065409069800063385520844523889896735333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7388bb0bdc75d0d
  have hBridge7 : q11EdgeS000G038082F02AtanP6 = N3.frac (146424591518850159282109755645582951622162877149330946615115069675779393180968945462325639442358358127681674980708309080001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bf6b685da9eb77b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15151925807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15151925807 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15151925807 : Int) * (8946929501198854752100435321327133006078190791347126185193835911526618365221662041705065409069800063385520844523889896735333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (135563212002624564757195173401150924084117626911282273540723943645183537575442252365143290854307715444741309074277961954370657131438731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanH0) = N3.frac (135563212002624564757195173401150924084117626911282273540723943645183537575442252365143290854307715444741309074277961954370657131438731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15151925807 : Int) * (146424591518850159282109755645582951622162877149330946615115069675779393180968945462325639442358358127681674980708309080001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2218614547013899055392659399972772270243082211436318162801301320495044910377523186016187402504446695456968172221180455488599579485807 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanP6) = N3.frac (2218614547013899055392659399972772270243082211436318162801301320495044910377523186016187402504446695456968172221180455488599579485807) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2218614547013899055392659399972772270243082211436318162801301320495044910377523186016187402504446695456968172221180455488599579485807 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2218614547013899055392659399972772270243082211436318162801301320495044910377523186016187402504446695456968172221180455488599579485807 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanP6) / (13 : Rat)) = N3.frac (2218614547013899055392659399972772270243082211436318162801301320495044910377523186016187402504446695456968172221180455488599579485807) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((135563212002624564757195173401150924084117626911282273540723943645183537575442252365143290854307715444741309074277961954370657131438731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2218614547013899055392659399972772270243082211436318162801301320495044910377523186016187402504446695456968172221180455488599579485807 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanH0) - ((q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanP6) / (13 : Rat))) = N3.frac (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((135563212002624564757195173401150924084117626911282273540723943645183537575442252365143290854307715444741309074277961954370657131438731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2218614547013899055392659399972772270243082211436318162801301320495044910377523186016187402504446695456968172221180455488599579485807 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2130516273338240283759936547692106757035282271225137643774655573589411710614876215747288667787723575877746760817626681894000285353545104849821872873200845255783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanH0) + ((q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanP6) / (13 : Rat))) = N3.frac (2130516273338240283759936547692106757035282271225137643774655573589411710614876215747288667787723575877746760817626681894000285353545104849821872873200845255783) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((946995363 : Int) * 1099511627776 - (15151925807 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G038082F02AtanUp - q11EdgeS000G038082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2130516273338240283759936547692106757035282271225137643774655573589411710614876215747288667787723575877746760817626681894000285353545104849821872873200845255783 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanH0) + ((q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G038082F02AtanUp - q11EdgeS000G038082F02AtanDown)) = N3.frac (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082F02AtanSeries.lo = N3.frac (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24548920fad85765
  have hBridge52 : q11EdgeS000G038082F02AtanSeries.hi = N3.frac (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e179687c9d7b743
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanH0) - ((q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanP6) / (13 : Rat))) = q11EdgeS000G038082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanH0) + ((q11EdgeS000G038082F02AtanDown * q11EdgeS000G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G038082F02AtanUp - q11EdgeS000G038082F02AtanDown)) = q11EdgeS000G038082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0f611bf177c51658 : q11EdgeS000G038082F02AtanShifted.lo = N3.frac (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73cf5679081043b8 : q11EdgeS000G038082F02AtanShifted.hi = N3.frac (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanShifted_exact : atanS q11EdgeS000G038082F02AtanReduced = q11EdgeS000G038082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082F02AtanReduced q11EdgeS000G038082F02AtanRatio q11EdgeS000G038082F02AtanIndex q11EdgeS000G038082F02AtanSeries q11EdgeS000G038082F02AtanShifted
    q11EdgeS000G038082F02AtanIndex_exact q11EdgeS000G038082F02AtanRatio_exact q11EdgeS000G038082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F02AtanSeries.lo = N3.frac (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24548920fad85765
  have hBridge5 : q11EdgeS000G038082F02AtanSeries.hi = N3.frac (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e179687c9d7b743
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082F02AtanSeries.lo) = N3.frac (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082F02AtanSeries.hi) = N3.frac (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082F02AtanShifted.lo = N3.frac (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f611bf177c51658
  have hBridge17 : q11EdgeS000G038082F02AtanShifted.hi = N3.frac (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73cf5679081043b8
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082F02AtanSeries.lo) = q11EdgeS000G038082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082F02AtanSeries.hi) = q11EdgeS000G038082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1d5ddbc48a864e08 : q11EdgeS000G038082F02AtanPositive.lo = N3.frac (4591638222678052536797035886794494432820912436972565745859649528706565849586535951903053109970236359223073857084593333763821431190818211704667988479188132295003613127337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94548c742529ff08 : q11EdgeS000G038082F02AtanPositive.hi = N3.frac (4591638222680734634503297736609154565039557272465818324753843763417022010310157837189209179816578763527918252446561980976810171329526938300942087384376230595399073118047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F02AtanPositive_exact : atanP q11EdgeS000G038082F02AtanMagnitude = q11EdgeS000G038082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082F02AtanMagnitude q11EdgeS000G038082F02AtanReduced q11EdgeS000G038082F02AtanShifted q11EdgeS000G038082F02AtanPositive
    q11EdgeS000G038082F02AtanReduced_exact q11EdgeS000G038082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F02AtanMagnitude = N3.frac (1533890670522166825709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (1533890670522166825709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1512752742509666825708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082F02AtanShifted.lo = N3.frac (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f611bf177c51658
  have hBridge24 : q11EdgeS000G038082F02AtanShifted.hi = N3.frac (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73cf5679081043b8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2130516273478859447208920417754690804251315447467583247110999199079862435861201085722425010146042764290241756658521086006364046681870558914295413684822686233703 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4591638222678052536797035886794494432820912436972565745859649528706565849586535951903053109970236359223073857084593333763821431190818211704667988479188132295003613127337405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082F02AtanShifted.hi) = N3.frac (4591638222678052536797035886794494432820912436972565745859649528706565849586535951903053109970236359223073857084593333763821431190818211704667988479188132295003613127337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2130516273338240283759921172693295950714828400095495832462822789029686456930008002729137637126494659642067668638927326078400768564111612069265336878115008613273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4591638222680734634503297736609154565039557272465818324753843763417022010310157837189209179816578763527918252446561980976810171329526938300942087384376230595399073118047343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082F02AtanShifted.lo) = N3.frac (4591638222680734634503297736609154565039557272465818324753843763417022010310157837189209179816578763527918252446561980976810171329526938300942087384376230595399073118047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082F02AtanPositive.lo = N3.frac (4591638222678052536797035886794494432820912436972565745859649528706565849586535951903053109970236359223073857084593333763821431190818211704667988479188132295003613127337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d5ddbc48a864e08
  have hBridge46 : q11EdgeS000G038082F02AtanPositive.hi = N3.frac (4591638222680734634503297736609154565039557272465818324753843763417022010310157837189209179816578763527918252446561980976810171329526938300942087384376230595399073118047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94548c742529ff08
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4591638222678052536797035886794494432820912436972565745859649528706565849586535951903053109970236359223073857084593333763821431190818211704667988479188132295003613127337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4591638222678052536797035886794494432820912436972565745859649528706565849586535951903053109970236359223073857084593333763821431190818211704667988479188132295003613127337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082F02AtanShifted.hi) = q11EdgeS000G038082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4591638222680734634503297736609154565039557272465818324753843763417022010310157837189209179816578763527918252446561980976810171329526938300942087384376230595399073118047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4591638222680734634503297736609154565039557272465818324753843763417022010310157837189209179816578763527918252446561980976810171329526938300942087384376230595399073118047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082F02AtanShifted.lo) = q11EdgeS000G038082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082F02AtanValue_exact : atanI q11EdgeS000G038082F02AtanArgument = q11EdgeS000G038082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082F02AtanArgument q11EdgeS000G038082F02AtanMagnitude q11EdgeS000G038082F02AtanPositive q11EdgeS000G038082F02AtanValue
    q11EdgeS000G038082F02AtanMagnitude_exact q11EdgeS000G038082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F02AtanArgument = N3.frac (1533890670522166825709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (1533890670522166825709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533890670522166825709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082F02AtanPositive.lo = N3.frac (4591638222678052536797035886794494432820912436972565745859649528706565849586535951903053109970236359223073857084593333763821431190818211704667988479188132295003613127337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d5ddbc48a864e08
  have hBridge10 : q11EdgeS000G038082F02AtanPositive.hi = N3.frac (4591638222680734634503297736609154565039557272465818324753843763417022010310157837189209179816578763527918252446561980976810171329526938300942087384376230595399073118047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94548c742529ff08
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711957859402 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4591638222678052536797035886794494432820912436972565745859649528706565849586535951903053109970236359223073857084593333763821431190818211704667988479188132295003613127337405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2531162154227998012679617053172739382895600255870586863884142791982998896841381761582049224194105823600128845191443428647715395654583423489313688821598664640112748749737951232 rfl
  have hInt13 : (4591638222678052536797035886794494432820912436972565745859649528706565849586535951903053109970236359223073857084593333763821431190818211704667988479188132295003613127337405557 : Int) * 1099511627776 < ((1711957859402 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 417835444425636198015265544699244693336372563409610204961354401534808040339589544912288801982301231577104968539075439324488430767604727112429981683670173759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G038082F02AtanPositive.lo) = N3.frac (1711957859402) 1099511627776 := root129_rdn_cert (1711957859402 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711957859404 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4591638222680734634503297736609154565039557272465818324753843763417022010310157837189209179816578763527918252446561980976810171329526938300942087384376230595399073118047343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2531162170440606199790540339234320716665510321255754877446898923182169104979814369822398355090669635251547052490860000546611575837873736798555472046041065145878453218101428223 rfl
  have hInt17 : (4591638222680734634503297736609154565039557272465818324753843763417022010310157837189209179816578763527918252446561980976810171329526938300942087384376230595399073118047343499 : Int) * 1099511627776 ≤ (1711957859404 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 417835428213028010904342258637663359566462498024442191398598270335637832201156936671939671085737419925686761239658867425592250584314413803188198459227773254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G038082F02AtanPositive.hi) = N3.frac (1711957859404) 1099511627776 := root129_rup_cert (1711957859404 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082F02AtanValue.lo = N3.frac (855978929701) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G038082F02AtanValue.hi = N3.frac (427989464851) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711957859402 : Int) * 549755813888 = (855978929701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082F02AtanPositive.lo) = q11EdgeS000G038082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711957859404 : Int) * 274877906944 = (427989464851 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082F02AtanPositive.hi) = q11EdgeS000G038082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082F02 : EV := ⟨⟨((3298068817157 : Rat) / 1099511627776), ((1649034408633 : Rat) / 549755813888)⟩, ⟨((3496845189703 : Rat) / 2199023255552), ((3496845189747 : Rat) / 2199023255552)⟩, ⟨((855978929701 : Rat) / 549755813888), ((427989464851 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G038082F02AtU_exact : edge q11EdgeS000G038082F02U q11EdgeS000G038082Y = q11EdgeS000G038082F02 := by
  refine q11Edge082_exact q11EdgeS000G038082F02U q11EdgeS000G038082Y q11EdgeS000G038082F02LogArgument q11EdgeS000G038082F02AtanArgument q11EdgeS000G038082F02LogValue q11EdgeS000G038082F02AtanValue q11EdgeS000G038082F02
    q11EdgeS000G038082F02LogArgument_exact q11EdgeS000G038082F02AtanArgument_exact q11EdgeS000G038082F02LogValue_exact q11EdgeS000G038082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F02U = N3.frac (1533890670522166825709) (312772648958280205000) := rfl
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
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (1533890670522166825709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533890670522166825709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082F02LogValue.lo = N3.frac (3496845189703) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G038082F02LogValue.hi = N3.frac (3496845189747) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496845189703 : Int) * (2199023255552 : Int) = (3496845189703 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.lo) = N3.frac (3496845189703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3496845189747 : Int) * (2199023255552 : Int) = (3496845189747 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.hi) = N3.frac (3496845189747) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082F02AtanValue.lo = N3.frac (855978929701) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G038082F02AtanValue.hi = N3.frac (427989464851) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496845189703 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297821934151 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297821934151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1533890670522166825709 : Int) * (1297821934151 : Int) * (687794328759860197826137948160000 : Int) = (1990716956793252830861142491888059 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.lo) - (1 : Rat))) = N3.frac (1990716956793252830861142491888059) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (855978929701 : Int) * (1074678638687281559103340544 : Int) = (113085131226478350932890625 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082F02AtanValue.lo) = N3.frac (113085131226478350932890625) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1990716956793252830861142491888059 : Int) * 1074678638687281559103340544 + (113085131226478350932890625 : Int) * 687794328759860197826137948160000) * (687794328759860197826137948160000 : Int) = (2063091440778198975458192491888059 : Int) * 687794328759860197826137948160000 * 1074678638687281559103340544 := rfl
  have hBridge57 : ((q11EdgeS000G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F02AtanValue.lo)) = N3.frac (2063091440778198975458192491888059) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3496845189747 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297821934195 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297821934195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137558865751972039565227589632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1533890670522166825709 : Int) * (1297821934195 : Int) * (137558865751972039565227589632000 : Int) = (398143391372148804072823566443851 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.hi) - (1 : Rat))) = N3.frac (398143391372148804072823566443851) (137558865751972039565227589632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (427989464851 : Int) * (537339319343640779551670272 : Int) = (56542565613305231491484375 : Int) * 62554529791656041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082F02AtanValue.hi) = N3.frac (56542565613305231491484375) (537339319343640779551670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137558865751972039565227589632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137558865751972039565227589632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((398143391372148804072823566443851 : Int) * 537339319343640779551670272 + (56542565613305231491484375 : Int) * 137558865751972039565227589632000) * (137558865751972039565227589632000 : Int) = (412618288169154943334643566443851 : Int) * 137558865751972039565227589632000 * 537339319343640779551670272 := rfl
  have hBridge77 : ((q11EdgeS000G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F02AtanValue.hi)) = N3.frac (412618288169154943334643566443851) (137558865751972039565227589632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687794328759860197826137948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3298068817157 : Int) * 687794328759860197826137948160000 ≤ (2063091440778198975458192491888059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 445750334517896765019242086006784 rfl
  have hInt80 : (2063091440778198975458192491888059 : Int) * 1099511627776 < ((3298068817157 : Int)+1) * 687794328759860197826137948160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242043994241963432806895862153215 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F02AtanValue.lo))) = N3.frac (3298068817157) 1099511627776 := root129_rdn_cert (3298068817157 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137558865751972039565227589632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3298068817266 : Int)-1) * 137558865751972039565227589632000 < (412618288169154943334643566443851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92855209991047875287608119525375 rfl
  have hInt84 : (412618288169154943334643566443851 : Int) * 1099511627776 ≤ (3298068817266 : Int) * 137558865751972039565227589632000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44703655760924164277619470106624 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F02AtanValue.hi))) = N3.frac (3298068817266) 1099511627776 := root129_rup_cert (3298068817266 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082F02.g.lo = N3.frac (3298068817157) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3298068817157 : Int) * 1099511627776 = (3298068817157 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F02AtanValue.lo))) = q11EdgeS000G038082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082F02.g.hi = N3.frac (1649034408633) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3298068817266 : Int) * 549755813888 = (1649034408633 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F02AtanValue.hi))) = q11EdgeS000G038082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082F02.l.lo = N3.frac (3496845189703) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496845189703 : Int) * 2199023255552 = (3496845189703 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.lo) = q11EdgeS000G038082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082F02.l.hi = N3.frac (3496845189747) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3496845189747 : Int) * 2199023255552 = (3496845189747 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F02LogValue.hi) = q11EdgeS000G038082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082F02.a.lo = N3.frac (855978929701) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855978929701 : Int) * 549755813888 = (855978929701 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G038082F02AtanValue.lo = q11EdgeS000G038082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082F02.a.hi = N3.frac (427989464851) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427989464851 : Int) * 274877906944 = (427989464851 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G038082F02AtanValue.hi = q11EdgeS000G038082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082F02_exact : edge (q11EdgeS000G038082X + frequencyEdge 2) q11EdgeS000G038082Y = q11EdgeS000G038082F02 := by
  rw [q11EdgeS000G038082F02U_exact]
  exact q11EdgeS000G038082F02AtU_exact

end Li2Lean.P0.Q11Data
end
