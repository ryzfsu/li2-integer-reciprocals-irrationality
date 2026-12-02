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
def q11EdgeS000G038082F01U : Rat := ((1221118021563886620709 : Rat) / 312772648958280205000)
def q11EdgeS000G038082F01LogArgument : Rat := ((1491576034588762302215227764792615627662681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082F01AtanArgument : Rat := ((1221118021563886620709 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082F01U_exact : q11EdgeS000G038082X + frequencyEdge 1 = q11EdgeS000G038082F01U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 2 + (3 : Int) * 312772648958280205000) * (312772648958280205000 : Int) = (1221118021563886620709 : Int) * 312772648958280205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G038082X + frequencyEdge 1) = N3.frac (1221118021563886620709) (312772648958280205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082F01U = N3.frac (1221118021563886620709) (312772648958280205000) := rfl
  have hInt9 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1221118021563886620709 : Int) * 312772648958280205000 = (1221118021563886620709 : Int) * 312772648958280205000 := rfl
  have hBridge12 : (q11EdgeS000G038082X + frequencyEdge 1) = q11EdgeS000G038082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082F01LogArgument_exact : q11EdgeS000G038082F01U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082F01LogArgument := by
  have hBridge1 : q11EdgeS000G038082F01U = N3.frac (1221118021563886620709) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1221118021563886620709 : Int) * (1221118021563886620709 : Int) * (97826729936379579405966631294842025000000 : Int) = (1491129222588100670015071514792615627662681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082F01U * q11EdgeS000G038082F01U) = N3.frac (1491129222588100670015071514792615627662681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01U ^ 2) = (q11EdgeS000G038082F01U * q11EdgeS000G038082F01U) := pow_two q11EdgeS000G038082F01U
  have hBridge8 : (q11EdgeS000G038082F01U ^ 2) = N3.frac (1491129222588100670015071514792615627662681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1491129222588100670015071514792615627662681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (1491576034588762302215227764792615627662681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082F01U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (1491576034588762302215227764792615627662681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082F01LogArgument = N3.frac (1491576034588762302215227764792615627662681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1491576034588762302215227764792615627662681 : Int) * 97826729936379579405966631294842025000000 = (1491576034588762302215227764792615627662681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082F01U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082F01AtanArgument_exact : q11EdgeS000G038082F01U / q11EdgeS000G038082Y = q11EdgeS000G038082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G038082F01U = N3.frac (1221118021563886620709) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1221118021563886620709 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (1221118021563886620709 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082F01U / q11EdgeS000G038082Y) = N3.frac (1221118021563886620709) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082F01AtanArgument = N3.frac (1221118021563886620709) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1221118021563886620709 : Int) * 21137928012500000000 = (1221118021563886620709 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082F01U / q11EdgeS000G038082Y) = q11EdgeS000G038082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082F01LogK : Int := 4
def q11EdgeS000G038082F01LogDown : Rat := ((523887104657 : Rat) / 549755813888)
def q11EdgeS000G038082F01LogUp : Rat := ((1047774209315 : Rat) / 1099511627776)
def q11EdgeS000G038082F01LogY : Rat := ((-25868709231 : Rat) / 1073642918545)
theorem q11EdgeS000G038082F01LogK_exact : logRed q11EdgeS000G038082F01LogArgument = q11EdgeS000G038082F01LogK := by
  have hBridge1 : q11EdgeS000G038082F01LogArgument = N3.frac (1491576034588762302215227764792615627662681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (23132567221939947977505528184598058247721 : Int) * 1491576034588762302215227764792615627662681 + (-352705062401640260691827630430663852350229 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082F01LogArgument.num = (1491576034588762302215227764792615627662681 : Int) ∧ q11EdgeS000G038082F01LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (23132567221939947977505528184598058247721) (-352705062401640260691827630430663852350229) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1491576034588762302215227764792615627662681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1491576034588762302215227764792615627662681 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1491576034588762302215227764792615627662681 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1491576034588762302215227764792615627662681 : Int) * 1 * (1565227678982073270495466100717472400000000 : Int) = (1491576034588762302215227764792615627662681 : Int) * 97826729936379579405966631294842025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082F01LogArgument / pow2z (4 : Int)) = N3.frac (1491576034588762302215227764792615627662681) (1565227678982073270495466100717472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1565227678982073270495466100717472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565227678982073270495466100717472399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1491576034588762302215227764792615627662681 : Int) * 3 ≤ (4 : Int) * 1565227678982073270495466100717472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1786182612162006175336181108492042717011957 rfl
  have hBridge42 : (q11EdgeS000G038082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1565227678982073270495466100717472400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565227678982073270495466100717472399999999 rfl
  have hInt45 : (2 : Int) * 1565227678982073270495466100717472400000000 ≤ (1491576034588762302215227764792615627662681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1344272745802140365654751092942902082988043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G038082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G038082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1491576034588762302215227764792615627662681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G038082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G038082F01LogDown_exact : rdn (q11EdgeS000G038082F01LogArgument / pow2z q11EdgeS000G038082F01LogK) = q11EdgeS000G038082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G038082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F01LogArgument = N3.frac (1491576034588762302215227764792615627662681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1565227678982073270495466100717472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1491576034588762302215227764792615627662681 : Int) * 1 * (1565227678982073270495466100717472400000000 : Int) = (1491576034588762302215227764792615627662681 : Int) * 97826729936379579405966631294842025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F01LogArgument / pow2z q11EdgeS000G038082F01LogK) = N3.frac (1491576034588762302215227764792615627662681) (1565227678982073270495466100717472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1565227678982073270495466100717472400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047774209314 : Int) * 1565227678982073270495466100717472400000000 ≤ (1491576034588762302215227764792615627662681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532080292009291660578539821472386958227456 rfl
  have hInt18 : (1491576034588762302215227764792615627662681 : Int) * 1099511627776 < ((1047774209314 : Int)+1) * 1565227678982073270495466100717472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033147386972781609916926279245085441772543 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082F01LogArgument / pow2z q11EdgeS000G038082F01LogK)) = N3.frac (1047774209314) 1099511627776 := root129_rdn_cert (1047774209314 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082F01LogDown = N3.frac (523887104657) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047774209314 : Int) * 549755813888 = (523887104657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082F01LogArgument / pow2z q11EdgeS000G038082F01LogK)) = q11EdgeS000G038082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082F01LogUp_exact : rup (q11EdgeS000G038082F01LogArgument / pow2z q11EdgeS000G038082F01LogK) = q11EdgeS000G038082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G038082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F01LogArgument = N3.frac (1491576034588762302215227764792615627662681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1565227678982073270495466100717472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1491576034588762302215227764792615627662681 : Int) * 1 * (1565227678982073270495466100717472400000000 : Int) = (1491576034588762302215227764792615627662681 : Int) * 97826729936379579405966631294842025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F01LogArgument / pow2z q11EdgeS000G038082F01LogK) = N3.frac (1491576034588762302215227764792615627662681) (1565227678982073270495466100717472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1565227678982073270495466100717472400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047774209315 : Int)-1) * 1565227678982073270495466100717472400000000 < (1491576034588762302215227764792615627662681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532080292009291660578539821472386958227455 rfl
  have hInt18 : (1491576034588762302215227764792615627662681 : Int) * 1099511627776 ≤ (1047774209315 : Int) * 1565227678982073270495466100717472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1033147386972781609916926279245085441772544 rfl
  have hBridge19 : (rup (q11EdgeS000G038082F01LogArgument / pow2z q11EdgeS000G038082F01LogK)) = N3.frac (1047774209315) 1099511627776 := root129_rup_cert (1047774209315 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082F01LogUp = N3.frac (1047774209315) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047774209315 : Int) * 1099511627776 = (1047774209315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082F01LogArgument / pow2z q11EdgeS000G038082F01LogK)) = q11EdgeS000G038082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082F01LogY_exact : logCoordinate q11EdgeS000G038082F01LogDown = q11EdgeS000G038082F01LogY := by
  have hBridge1 : q11EdgeS000G038082F01LogDown = N3.frac (523887104657) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((523887104657 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25868709231 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082F01LogDown - (1 : Rat)) = N3.frac (-25868709231) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((523887104657 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073642918545 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082F01LogDown + (1 : Rat)) = N3.frac (1073642918545) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25868709231 : Int) * 549755813888 * (1073642918545 : Int) = (-25868709231 : Int) * 549755813888 * (1073642918545 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082F01LogDown - (1 : Rat)) / (q11EdgeS000G038082F01LogDown + (1 : Rat))) = N3.frac (-25868709231) (1073642918545) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082F01LogDown = ((q11EdgeS000G038082F01LogDown - (1 : Rat)) / (q11EdgeS000G038082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082F01LogDown = N3.frac (-25868709231) (1073642918545) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt23 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25868709231 : Int) * 1073642918545 = (-25868709231 : Int) * 1073642918545 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082F01LogDown = q11EdgeS000G038082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082F01LogH0 : Rat := ((156737684727975945785426269164539835281982604346794759400432089037161692890022673475704960758913750038118475595894915579932 : Rat) / 156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125)
def q11EdgeS000G038082F01LogH1 : Rat := ((135994375678568319121646369929445481787590276970196853496591277716701583595814069443427243401988461 : Rat) / 407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375)
def q11EdgeS000G038082F01LogH2 : Rat := ((23597176292480403665929825191709108613820239875024429239176506726052000992 : Rat) / 117936954550080337548246497968529992482447911737990554670667371207368078125)
def q11EdgeS000G038082F01LogH3 : Rat := ((14622724113348911116499115419173051193375076787447 : Rat) / 102312849666614960749675526918335959348814383498125)
def q11EdgeS000G038082F01LogH4 : Rat := ((12685822993015582775589524 : Rat) / 114118202537640724986785475)
def q11EdgeS000G038082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082F01LogP1 : Rat := ((669190117278024611361 : Rat) / 1152709116541825504917025)
def q11EdgeS000G038082F01LogP2 : Rat := ((447815413062576333488391922996435090272321 : Rat) / 1328738307358635853891889959978389082452134850625)
def q11EdgeS000G038082F01LogP3 : Rat := ((299673648786252491106716476983345882438175356412981997680438881 : Rat) / 1531648760390653734392811661928960941330492360233643567151524301394390625)
def q11EdgeS000G038082F01LogP4 : Rat := ((200538644176405862254175716917875995410380652658833421923353602307932500361938727041 : Rat) / 1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625)
def q11EdgeS000G038082F01LogP5 : Rat := ((134198478815185086211364837521851619855660118344863199360945055614694942356750605155946860219069086512801 : Rat) / 2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625)
def q11EdgeS000G038082F01LogP6 : Rat := ((89804295776866209136267547690131864401242424662911066048283004570407028043972285513436767049065176244959297286647784776532161 : Rat) / 2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625)
theorem q11EdgeS000G038082F01LogH6_exact : hsum (q11EdgeS000G038082F01LogY ^ 2) 6 0 = q11EdgeS000G038082F01LogH6 := by
  have hBridge1 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt2 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge6 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge8 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082F01LogH5_exact : hsum (q11EdgeS000G038082F01LogY ^ 2) 5 1 = q11EdgeS000G038082F01LogH5 := by
  have hBridge1 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt2 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge6 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge8 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669190117278024611361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1152709116541825504917025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH6)) = q11EdgeS000G038082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 5 0 q11EdgeS000G038082F01LogH6 q11EdgeS000G038082F01LogH5 q11EdgeS000G038082F01LogH6_exact hBridge32
theorem q11EdgeS000G038082F01LogH4_exact : hsum (q11EdgeS000G038082F01LogY ^ 2) 4 2 = q11EdgeS000G038082F01LogH4 := by
  have hBridge1 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt2 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge6 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge8 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F01LogH4 = N3.frac (12685822993015582775589524) (114118202537640724986785475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12679800281960080554087275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669190117278024611361 : Int) * (1 : Int) * (12679800281960080554087275 : Int) = (669190117278024611361 : Int) * 1152709116541825504917025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH5) = N3.frac (669190117278024611361) (12679800281960080554087275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12679800281960080554087275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114118202537640724986785475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12679800281960080554087275 + (669190117278024611361 : Int) * 9) * (114118202537640724986785475 : Int) = (12685822993015582775589524 : Int) * 9 * 12679800281960080554087275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH5)) = N3.frac (12685822993015582775589524) (114118202537640724986785475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114118202537640724986785475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114118202537640724986785475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12685822993015582775589524 : Int) * 114118202537640724986785475 = (12685822993015582775589524 : Int) * 114118202537640724986785475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH5)) = q11EdgeS000G038082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 4 1 q11EdgeS000G038082F01LogH5 q11EdgeS000G038082F01LogH4 q11EdgeS000G038082F01LogH5_exact hBridge32
theorem q11EdgeS000G038082F01LogH3_exact : hsum (q11EdgeS000G038082F01LogY ^ 2) 3 3 = q11EdgeS000G038082F01LogH3 := by
  have hBridge1 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt2 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge6 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge8 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F01LogH3 = N3.frac (14622724113348911116499115419173051193375076787447) (102312849666614960749675526918335959348814383498125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F01LogH4 = N3.frac (12685822993015582775589524) (114118202537640724986785475) := rfl
  have hInt19 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114118202537640724986785475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14616121380944994392810789559762279906973483356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669190117278024611361 : Int) * (12685822993015582775589524 : Int) * (14616121380944994392810789559762279906973483356875 : Int) = (943247486273817669760837058681612343084775796 : Int) * 1152709116541825504917025 * 114118202537640724986785475 := rfl
  have hBridge23 : ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH4) = N3.frac (943247486273817669760837058681612343084775796) (14616121380944994392810789559762279906973483356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14616121380944994392810789559762279906973483356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102312849666614960749675526918335959348814383498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14616121380944994392810789559762279906973483356875 + (943247486273817669760837058681612343084775796 : Int) * 7) * (102312849666614960749675526918335959348814383498125 : Int) = (14622724113348911116499115419173051193375076787447 : Int) * 7 * 14616121380944994392810789559762279906973483356875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH4)) = N3.frac (14622724113348911116499115419173051193375076787447) (102312849666614960749675526918335959348814383498125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102312849666614960749675526918335959348814383498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102312849666614960749675526918335959348814383498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14622724113348911116499115419173051193375076787447 : Int) * 102312849666614960749675526918335959348814383498125 = (14622724113348911116499115419173051193375076787447 : Int) * 102312849666614960749675526918335959348814383498125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH4)) = q11EdgeS000G038082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 3 2 q11EdgeS000G038082F01LogH4 q11EdgeS000G038082F01LogH3 q11EdgeS000G038082F01LogH4_exact hBridge32
theorem q11EdgeS000G038082F01LogH2_exact : hsum (q11EdgeS000G038082F01LogY ^ 2) 2 4 = q11EdgeS000G038082F01LogH2 := by
  have hBridge1 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt2 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge6 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge8 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F01LogH2 = N3.frac (23597176292480403665929825191709108613820239875024429239176506726052000992) (117936954550080337548246497968529992482447911737990554670667371207368078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F01LogH3 = N3.frac (14622724113348911116499115419173051193375076787447) (102312849666614960749675526918335959348814383498125) := rfl
  have hInt19 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102312849666614960749675526918335959348814383498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117936954550080337548246497968529992482447911737990554670667371207368078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669190117278024611361 : Int) * (14622724113348911116499115419173051193375076787447 : Int) * (117936954550080337548246497968529992482447911737990554670667371207368078125 : Int) = (9785382464336156280525598003110117330657527426318305043032484578385367 : Int) * 1152709116541825504917025 * 102312849666614960749675526918335959348814383498125 := rfl
  have hBridge23 : ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH3) = N3.frac (9785382464336156280525598003110117330657527426318305043032484578385367) (117936954550080337548246497968529992482447911737990554670667371207368078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117936954550080337548246497968529992482447911737990554670667371207368078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117936954550080337548246497968529992482447911737990554670667371207368078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117936954550080337548246497968529992482447911737990554670667371207368078125 + (9785382464336156280525598003110117330657527426318305043032484578385367 : Int) * 5) * (117936954550080337548246497968529992482447911737990554670667371207368078125 : Int) = (23597176292480403665929825191709108613820239875024429239176506726052000992 : Int) * 5 * 117936954550080337548246497968529992482447911737990554670667371207368078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH3)) = N3.frac (23597176292480403665929825191709108613820239875024429239176506726052000992) (117936954550080337548246497968529992482447911737990554670667371207368078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117936954550080337548246497968529992482447911737990554670667371207368078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117936954550080337548246497968529992482447911737990554670667371207368078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23597176292480403665929825191709108613820239875024429239176506726052000992 : Int) * 117936954550080337548246497968529992482447911737990554670667371207368078125 = (23597176292480403665929825191709108613820239875024429239176506726052000992 : Int) * 117936954550080337548246497968529992482447911737990554670667371207368078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH3)) = q11EdgeS000G038082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 2 3 q11EdgeS000G038082F01LogH3 q11EdgeS000G038082F01LogH2 q11EdgeS000G038082F01LogH3_exact hBridge32
theorem q11EdgeS000G038082F01LogH1_exact : hsum (q11EdgeS000G038082F01LogY ^ 2) 1 5 = q11EdgeS000G038082F01LogH1 := by
  have hBridge1 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt2 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge6 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge8 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F01LogH1 = N3.frac (135994375678568319121646369929445481787590276970196853496591277716701583595814069443427243401988461) (407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F01LogH2 = N3.frac (23597176292480403665929825191709108613820239875024429239176506726052000992) (117936954550080337548246497968529992482447911737990554670667371207368078125) := rfl
  have hInt19 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117936954550080337548246497968529992482447911737990554670667371207368078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135947002687056533571694335902256208072143661971054883178175701087693800839743731025026211842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669190117278024611361 : Int) * (23597176292480403665929825191709108613820239875024429239176506726052000992 : Int) * (135947002687056533571694335902256208072143661971054883178175701087693800839743731025026211842578125 : Int) = (15790997170595183317344675729757905148871666380656772805192209669260918690112806133677186470112 : Int) * 1152709116541825504917025 * 117936954550080337548246497968529992482447911737990554670667371207368078125 := rfl
  have hBridge23 : ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH2) = N3.frac (15790997170595183317344675729757905148871666380656772805192209669260918690112806133677186470112) (135947002687056533571694335902256208072143661971054883178175701087693800839743731025026211842578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135947002687056533571694335902256208072143661971054883178175701087693800839743731025026211842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 135947002687056533571694335902256208072143661971054883178175701087693800839743731025026211842578125 + (15790997170595183317344675729757905148871666380656772805192209669260918690112806133677186470112 : Int) * 3) * (407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375 : Int) = (135994375678568319121646369929445481787590276970196853496591277716701583595814069443427243401988461 : Int) * 3 * 135947002687056533571694335902256208072143661971054883178175701087693800839743731025026211842578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH2)) = N3.frac (135994375678568319121646369929445481787590276970196853496591277716701583595814069443427243401988461) (407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135994375678568319121646369929445481787590276970196853496591277716701583595814069443427243401988461 : Int) * 407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375 = (135994375678568319121646369929445481787590276970196853496591277716701583595814069443427243401988461 : Int) * 407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH2)) = q11EdgeS000G038082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 1 4 q11EdgeS000G038082F01LogH2 q11EdgeS000G038082F01LogH1 q11EdgeS000G038082F01LogH2_exact hBridge32
theorem q11EdgeS000G038082F01LogH0_exact : hsum (q11EdgeS000G038082F01LogY ^ 2) 0 6 = q11EdgeS000G038082F01LogH0 := by
  have hBridge1 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt2 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge6 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge8 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F01LogH0 = N3.frac (156737684727975945785426269164539835281982604346794759400432089037161692890022673475704960758913750038118475595894915579932) (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F01LogH1 = N3.frac (135994375678568319121646369929445481787590276970196853496591277716701583595814069443427243401988461) (407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375) := rfl
  have hInt19 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (669190117278024611361 : Int) * (135994375678568319121646369929445481787590276970196853496591277716701583595814069443427243401988461 : Int) * (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 : Int) = (30335364069830957103607886368797886861556474552660209403919035003157956502005491693044220485529620390652443454710501807 : Int) * 1152709116541825504917025 * 407841008061169600715083007706768624216430985913164649534527103263081402519231193075078635527734375 := rfl
  have hBridge23 : ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH1) = N3.frac (30335364069830957103607886368797886861556474552660209403919035003157956502005491693044220485529620390652443454710501807) (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 + (30335364069830957103607886368797886861556474552660209403919035003157956502005491693044220485529620390652443454710501807 : Int) * 1) * (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 : Int) = (156737684727975945785426269164539835281982604346794759400432089037161692890022673475704960758913750038118475595894915579932 : Int) * 1 * 156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH1)) = N3.frac (156737684727975945785426269164539835281982604346794759400432089037161692890022673475704960758913750038118475595894915579932) (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (156737684727975945785426269164539835281982604346794759400432089037161692890022673475704960758913750038118475595894915579932 : Int) * 156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 = (156737684727975945785426269164539835281982604346794759400432089037161692890022673475704960758913750038118475595894915579932 : Int) * 156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082F01LogY ^ 2) * q11EdgeS000G038082F01LogH1)) = q11EdgeS000G038082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 0 5 q11EdgeS000G038082F01LogH1 q11EdgeS000G038082F01LogH0 q11EdgeS000G038082F01LogH1_exact hBridge32
theorem q11EdgeS000G038082F01LogP0_exact : (q11EdgeS000G038082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082F01LogP0 := by
  have hBridge1 : q11EdgeS000G038082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082F01LogP1_exact : (q11EdgeS000G038082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082F01LogP1 := by
  have hBridge1 : q11EdgeS000G038082F01LogP1 = N3.frac (669190117278024611361) (1152709116541825504917025) := rfl
  have hBridge2 : q11EdgeS000G038082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt4 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge8 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge10 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (669190117278024611361 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1 * 1152709116541825504917025 := rfl
  have hBridge15 : (q11EdgeS000G038082F01LogP0 * (q11EdgeS000G038082F01LogY ^ 2)) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (669190117278024611361 : Int) * 1152709116541825504917025 = (669190117278024611361 : Int) * 1152709116541825504917025 := rfl
  have hBridge19 : (q11EdgeS000G038082F01LogP0 * (q11EdgeS000G038082F01LogY ^ 2)) = q11EdgeS000G038082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 0 q11EdgeS000G038082F01LogP0 q11EdgeS000G038082F01LogP1 q11EdgeS000G038082F01LogP0_exact hBridge19
theorem q11EdgeS000G038082F01LogP2_exact : (q11EdgeS000G038082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082F01LogP2 := by
  have hBridge1 : q11EdgeS000G038082F01LogP2 = N3.frac (447815413062576333488391922996435090272321) (1328738307358635853891889959978389082452134850625) := rfl
  have hBridge2 : q11EdgeS000G038082F01LogP1 = N3.frac (669190117278024611361) (1152709116541825504917025) := rfl
  have hBridge3 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt4 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge8 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge10 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge9.trans hBridge8
  have hInt11 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1328738307358635853891889959978389082452134850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (669190117278024611361 : Int) * (669190117278024611361 : Int) * (1328738307358635853891889959978389082452134850625 : Int) = (447815413062576333488391922996435090272321 : Int) * 1152709116541825504917025 * 1152709116541825504917025 := rfl
  have hBridge15 : (q11EdgeS000G038082F01LogP1 * (q11EdgeS000G038082F01LogY ^ 2)) = N3.frac (447815413062576333488391922996435090272321) (1328738307358635853891889959978389082452134850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1328738307358635853891889959978389082452134850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1328738307358635853891889959978389082452134850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (447815413062576333488391922996435090272321 : Int) * 1328738307358635853891889959978389082452134850625 = (447815413062576333488391922996435090272321 : Int) * 1328738307358635853891889959978389082452134850625 := rfl
  have hBridge19 : (q11EdgeS000G038082F01LogP1 * (q11EdgeS000G038082F01LogY ^ 2)) = q11EdgeS000G038082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 1 q11EdgeS000G038082F01LogP1 q11EdgeS000G038082F01LogP2 q11EdgeS000G038082F01LogP1_exact hBridge19
theorem q11EdgeS000G038082F01LogP3_exact : (q11EdgeS000G038082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082F01LogP3 := by
  have hBridge1 : q11EdgeS000G038082F01LogP3 = N3.frac (299673648786252491106716476983345882438175356412981997680438881) (1531648760390653734392811661928960941330492360233643567151524301394390625) := rfl
  have hBridge2 : q11EdgeS000G038082F01LogP2 = N3.frac (447815413062576333488391922996435090272321) (1328738307358635853891889959978389082452134850625) := rfl
  have hBridge3 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt4 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge8 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge10 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge9.trans hBridge8
  have hInt11 : (1328738307358635853891889959978389082452134850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1531648760390653734392811661928960941330492360233643567151524301394390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (447815413062576333488391922996435090272321 : Int) * (669190117278024611361 : Int) * (1531648760390653734392811661928960941330492360233643567151524301394390625 : Int) = (299673648786252491106716476983345882438175356412981997680438881 : Int) * 1328738307358635853891889959978389082452134850625 * 1152709116541825504917025 := rfl
  have hBridge15 : (q11EdgeS000G038082F01LogP2 * (q11EdgeS000G038082F01LogY ^ 2)) = N3.frac (299673648786252491106716476983345882438175356412981997680438881) (1531648760390653734392811661928960941330492360233643567151524301394390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1531648760390653734392811661928960941330492360233643567151524301394390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1531648760390653734392811661928960941330492360233643567151524301394390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (299673648786252491106716476983345882438175356412981997680438881 : Int) * 1531648760390653734392811661928960941330492360233643567151524301394390625 = (299673648786252491106716476983345882438175356412981997680438881 : Int) * 1531648760390653734392811661928960941330492360233643567151524301394390625 := rfl
  have hBridge19 : (q11EdgeS000G038082F01LogP2 * (q11EdgeS000G038082F01LogY ^ 2)) = q11EdgeS000G038082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 2 q11EdgeS000G038082F01LogP2 q11EdgeS000G038082F01LogP3 q11EdgeS000G038082F01LogP2_exact hBridge19
theorem q11EdgeS000G038082F01LogP4_exact : (q11EdgeS000G038082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082F01LogP4 := by
  have hBridge1 : q11EdgeS000G038082F01LogP4 = N3.frac (200538644176405862254175716917875995410380652658833421923353602307932500361938727041) (1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625) := rfl
  have hBridge2 : q11EdgeS000G038082F01LogP3 = N3.frac (299673648786252491106716476983345882438175356412981997680438881) (1531648760390653734392811661928960941330492360233643567151524301394390625) := rfl
  have hBridge3 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt4 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge8 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge10 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge9.trans hBridge8
  have hInt11 : (1531648760390653734392811661928960941330492360233643567151524301394390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (299673648786252491106716476983345882438175356412981997680438881 : Int) * (669190117278024611361 : Int) * (1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625 : Int) = (200538644176405862254175716917875995410380652658833421923353602307932500361938727041 : Int) * 1531648760390653734392811661928960941330492360233643567151524301394390625 * 1152709116541825504917025 := rfl
  have hBridge15 : (q11EdgeS000G038082F01LogP3 * (q11EdgeS000G038082F01LogY ^ 2)) = N3.frac (200538644176405862254175716917875995410380652658833421923353602307932500361938727041) (1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200538644176405862254175716917875995410380652658833421923353602307932500361938727041 : Int) * 1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625 = (200538644176405862254175716917875995410380652658833421923353602307932500361938727041 : Int) * 1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625 := rfl
  have hBridge19 : (q11EdgeS000G038082F01LogP3 * (q11EdgeS000G038082F01LogY ^ 2)) = q11EdgeS000G038082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 3 q11EdgeS000G038082F01LogP3 q11EdgeS000G038082F01LogP4 q11EdgeS000G038082F01LogP3_exact hBridge19
theorem q11EdgeS000G038082F01LogP5_exact : (q11EdgeS000G038082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082F01LogP5 := by
  have hBridge1 : q11EdgeS000G038082F01LogP5 = N3.frac (134198478815185086211364837521851619855660118344863199360945055614694942356750605155946860219069086512801) (2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625) := rfl
  have hBridge2 : q11EdgeS000G038082F01LogP4 = N3.frac (200538644176405862254175716917875995410380652658833421923353602307932500361938727041) (1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625) := rfl
  have hBridge3 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt4 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge8 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge10 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge9.trans hBridge8
  have hInt11 : (1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200538644176405862254175716917875995410380652658833421923353602307932500361938727041 : Int) * (669190117278024611361 : Int) * (2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625 : Int) = (134198478815185086211364837521851619855660118344863199360945055614694942356750605155946860219069086512801 : Int) * 1765545489442292643788238128600729974962904700922790690625658455684335075840827675649691062890625 * 1152709116541825504917025 := rfl
  have hBridge15 : (q11EdgeS000G038082F01LogP4 * (q11EdgeS000G038082F01LogY ^ 2)) = N3.frac (134198478815185086211364837521851619855660118344863199360945055614694942356750605155946860219069086512801) (2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134198478815185086211364837521851619855660118344863199360945055614694942356750605155946860219069086512801 : Int) * 2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625 = (134198478815185086211364837521851619855660118344863199360945055614694942356750605155946860219069086512801 : Int) * 2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625 := rfl
  have hBridge19 : (q11EdgeS000G038082F01LogP4 * (q11EdgeS000G038082F01LogY ^ 2)) = q11EdgeS000G038082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 4 q11EdgeS000G038082F01LogP4 q11EdgeS000G038082F01LogP5 q11EdgeS000G038082F01LogP4_exact hBridge19
theorem q11EdgeS000G038082F01LogP6_exact : (q11EdgeS000G038082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082F01LogP6 := by
  have hBridge1 : q11EdgeS000G038082F01LogP6 = N3.frac (89804295776866209136267547690131864401242424662911066048283004570407028043972285513436767049065176244959297286647784776532161) (2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625) := rfl
  have hBridge2 : q11EdgeS000G038082F01LogP5 = N3.frac (134198478815185086211364837521851619855660118344863199360945055614694942356750605155946860219069086512801) (2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625) := rfl
  have hBridge3 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hInt4 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge8 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge10 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge9.trans hBridge8
  have hInt11 : (2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134198478815185086211364837521851619855660118344863199360945055614694942356750605155946860219069086512801 : Int) * (669190117278024611361 : Int) * (2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625 : Int) = (89804295776866209136267547690131864401242424662911066048283004570407028043972285513436767049065176244959297286647784776532161 : Int) * 2035160381349430062705489107508714771365208413925222067415950259768292661474294389402752162836730135295166534447275390625 * 1152709116541825504917025 := rfl
  have hBridge15 : (q11EdgeS000G038082F01LogP5 * (q11EdgeS000G038082F01LogY ^ 2)) = N3.frac (89804295776866209136267547690131864401242424662911066048283004570407028043972285513436767049065176244959297286647784776532161) (2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89804295776866209136267547690131864401242424662911066048283004570407028043972285513436767049065176244959297286647784776532161 : Int) * 2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625 = (89804295776866209136267547690131864401242424662911066048283004570407028043972285513436767049065176244959297286647784776532161 : Int) * 2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625 := rfl
  have hBridge19 : (q11EdgeS000G038082F01LogP5 * (q11EdgeS000G038082F01LogY ^ 2)) = q11EdgeS000G038082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01LogY ^ 2) 5 q11EdgeS000G038082F01LogP5 q11EdgeS000G038082F01LogP6 q11EdgeS000G038082F01LogP5_exact hBridge19
def q11EdgeS000G038082F01LogPositive : QI := ⟨((1497749642751 : Rat) / 549755813888), ((2925292271 : Rat) / 1073741824)⟩
theorem q11EdgeS000G038082F01LogPositive_exact : logPos q11EdgeS000G038082F01LogArgument q11EdgeS000G038082F01LogK = q11EdgeS000G038082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082F01LogArgument q11EdgeS000G038082F01LogK q11EdgeS000G038082F01LogDown q11EdgeS000G038082F01LogUp q11EdgeS000G038082F01LogY q11EdgeS000G038082F01LogH0 q11EdgeS000G038082F01LogP6 q11EdgeS000G038082F01LogPositive
    q11EdgeS000G038082F01LogDown_exact q11EdgeS000G038082F01LogUp_exact q11EdgeS000G038082F01LogY_exact q11EdgeS000G038082F01LogH0_exact q11EdgeS000G038082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F01LogDown = N3.frac (523887104657) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G038082F01LogUp = N3.frac (1047774209315) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082F01LogY = N3.frac (-25868709231) (1073642918545) := rfl
  have hBridge7 : q11EdgeS000G038082F01LogH0 = N3.frac (156737684727975945785426269164539835281982604346794759400432089037161692890022673475704960758913750038118475595894915579932) (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125) := rfl
  have hBridge8 : q11EdgeS000G038082F01LogP6 = N3.frac (89804295776866209136267547690131864401242424662911066048283004570407028043972285513436767049065176244959297286647784776532161) (2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (523887104657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523887104656 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073642918545 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073642918544 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25868709231 : Int) * 1 < (0 : Int) * 1073642918545 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25868709230 rfl
  have hBridge16 : q11EdgeS000G038082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G038082F01LogY) = N3.frac (25868709231) (1073642918545) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25868709231) (1073642918545))
  have hInt18 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25868709231 : Int) * (156737684727975945785426269164539835281982604346794759400432089037161692890022673475704960758913750038118475595894915579932 : Int) * (168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125 : Int) = (-4054601591768159072685412074406622294826242885047350317764381607064238586903716601140267772616604891143902011519175028368552646752292 : Int) * 1073642918545 * 156707349363906114828322661278171037395121047872242099191028170002158534933520667984011916538428220417727823152440205078125 := rfl
  have hBridge22 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogH0) = N3.frac (-4054601591768159072685412074406622294826242885047350317764381607064238586903716601140267772616604891143902011519175028368552646752292) (168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4054601591768159072685412074406622294826242885047350317764381607064238586903716601140267772616604891143902011519175028368552646752292 : Int) * (168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125 : Int) = (-8109203183536318145370824148813244589652485770094700635528763214128477173807433202280535545233209782287804023038350056737105293504584 : Int) * 1 * 168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogH0)) = N3.frac (-8109203183536318145370824148813244589652485770094700635528763214128477173807433202280535545233209782287804023038350056737105293504584) (168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2518710377173000085440984245775378974191571985121474333405184120150954779243094303330269895298255252539435360281499696690276784174821155217707134312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25868709231 : Int) * (89804295776866209136267547690131864401242424662911066048283004570407028043972285513436767049065176244959297286647784776532161 : Int) * (2518710377173000085440984245775378974191571985121474333405184120150954779243094303330269895298255252539435360281499696690276784174821155217707134312744140625 : Int) = (2323121215146473220535340847817446888243660198746269557615269252030903475788381736169609270296948954648620490938378803094378785429078191 : Int) * 1073642918545 * 2345947925206226215896849010009113908891452218171882799585986739006824992147319023819035732061598508644811992389146612745776878703700215087890625 := rfl
  have hBridge32 : ((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) = N3.frac (2323121215146473220535340847817446888243660198746269557615269252030903475788381736169609270296948954648620490938378803094378785429078191) (2518710377173000085440984245775378974191571985121474333405184120150954779243094303330269895298255252539435360281499696690276784174821155217707134312744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073642918545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25868709231 : Int) * (-25868709231 : Int) * (1152709116541825504917025 : Int) = (669190117278024611361 : Int) * 1073642918545 * 1073642918545 := rfl
  have hBridge37 : (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) = N3.frac (669190117278024611361) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G038082F01LogY ^ 2) = (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogY) := pow_two q11EdgeS000G038082F01LogY
  have hBridge39 : (q11EdgeS000G038082F01LogY ^ 2) = N3.frac (669190117278024611361) (1152709116541825504917025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1152709116541825504917025 - (669190117278024611361 : Int) * 1) * (1152709116541825504917025 : Int) = (1152039926424547480305664 : Int) * 1 * 1152709116541825504917025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2)) = N3.frac (1152039926424547480305664) (1152709116541825504917025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2518710377173000085440984245775378974191571985121474333405184120150954779243094303330269895298255252539435360281499696690276784174821155217707134312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1152709116541825504917025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2517248172989392745937574896262924584072321892765558865979650891450634370988482188189777268488740574161589677341520214627510002180930313053745971200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1152039926424547480305664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2323121215146473220535340847817446888243660198746269557615269252030903475788381736169609270296948954648620490938378803094378785429078191 : Int) * 1152709116541825504917025 * (2517248172989392745937574896262924584072321892765558865979650891450634370988482188189777268488740574161589677341520214627510002180930313053745971200000000000 : Int) = (2323121215146473220535340847817446888243660198746269557615269252030903475788381736169609270296948954648620490938378803094378785429078191 : Int) * 2518710377173000085440984245775378974191571985121474333405184120150954779243094303330269895298255252539435360281499696690276784174821155217707134312744140625 * (1152039926424547480305664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) / ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2))) = N3.frac (2323121215146473220535340847817446888243660198746269557615269252030903475788381736169609270296948954648620490938378803094378785429078191) (2517248172989392745937574896262924584072321892765558865979650891450634370988482188189777268488740574161589677341520214627510002180930313053745971200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2517248172989392745937574896262924584072321892765558865979650891450634370988482188189777268488740574161589677341520214627510002180930313053745971200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1258624086494696372968787448131462292036160946382779432989825445725317185494241094094888634244370287080794838670760107313755001090465156526872985600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2323121215146473220535340847817446888243660198746269557615269252030903475788381736169609270296948954648620490938378803094378785429078191 : Int) * (1258624086494696372968787448131462292036160946382779432989825445725317185494241094094888634244370287080794838670760107313755001090465156526872985600000000000 : Int) = (2323121215146473220535340847817446888243660198746269557615269252030903475788381736169609270296948954648620490938378803094378785429078191 : Int) * 1 * 2517248172989392745937574896262924584072321892765558865979650891450634370988482188189777268488740574161589677341520214627510002180930313053745971200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) / ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2)))) = N3.frac (2323121215146473220535340847817446888243660198746269557615269252030903475788381736169609270296948954648620490938378803094378785429078191) (1258624086494696372968787448131462292036160946382779432989825445725317185494241094094888634244370287080794838670760107313755001090465156526872985600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G038082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G038082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G038082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G038082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047774209315 : Int) * 549755813888 - (523887104657 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G038082F01LogUp - q11EdgeS000G038082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047774209314 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (523887104657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1047774209314 : Int) = (1 : Int) * 1099511627776 * (523887104657 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G038082F01LogUp - q11EdgeS000G038082F01LogDown) / q11EdgeS000G038082F01LogDown) = N3.frac (1) (1047774209314) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1258624086494696372968787448131462292036160946382779432989825445725317185494241094094888634244370287080794838670760107313755001090465156526872985600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2768972990288332020531332385889217042479554082042114752577615980595697808087330407008754995337614631577748645075672236090261002399023344359120568320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8109203183536318145370824148813244589652485770094700635528763214128477173807433202280535545233209782287804023038350056737105293504584 : Int) * 1258624086494696372968787448131462292036160946382779432989825445725317185494241094094888634244370287080794838670760107313755001090465156526872985600000000000 - (2323121215146473220535340847817446888243660198746269557615269252030903475788381736169609270296948954648620490938378803094378785429078191 : Int) * 168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125) * (2768972990288332020531332385889217042479554082042114752577615980595697808087330407008754995337614631577748645075672236090261002399023344359120568320000000000 : Int) = (-133458940556041230767431928586832605261914687666332675108819070589733999640168074412554356488477918840292864675844755730705870403304698204169148443402617217 : Int) * 168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125 * 1258624086494696372968787448131462292036160946382779432989825445725317185494241094094888634244370287080794838670760107313755001090465156526872985600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) / ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2))))) = N3.frac (-133458940556041230767431928586832605261914687666332675108819070589733999640168074412554356488477918840292864675844755730705870403304698204169148443402617217) (2768972990288332020531332385889217042479554082042114752577615980595697808087330407008754995337614631577748645075672236090261002399023344359120568320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G038082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2768972990288332020531332385889217042479554082042114752577615980595697808087330407008754995337614631577748645075672236090261002399023344359120568320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-133458940556041230767431928586832605261914687666332675108819070589733999640168074412554356488477918840292864675844755730705870403304698204169148443402617217 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2768972990288332020531332385889217042479554082042114752577615980595697808087330407008754995337614631577748645075672236090261002399023344359120568320000000000) * (135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000 : Int) = (368347868383982003331533783604750028056088853367867354799536099371582565324362133568695523616619357692782661166322428139986713924388195834816552335142303025332282787 : Int) * 2768972990288332020531332385889217042479554082042114752577615980595697808087330407008754995337614631577748645075672236090261002399023344359120568320000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) / ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2))))) + ((q11EdgeS000G038082F01LogK : Rat) * L2.lo)) = N3.frac (368347868383982003331533783604750028056088853367867354799536099371582565324362133568695523616619357692782661166322428139986713924388195834816552335142303025332282787) (135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1258624086494696372968787448131462292036160946382779432989825445725317185494241094094888634244370287080794838670760107313755001090465156526872985600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8109203183536318145370824148813244589652485770094700635528763214128477173807433202280535545233209782287804023038350056737105293504584 : Int) * 1258624086494696372968787448131462292036160946382779432989825445725317185494241094094888634244370287080794838670760107313755001090465156526872985600000000000 + (2323121215146473220535340847817446888243660198746269557615269252030903475788381736169609270296948954648620490938378803094378785429078191 : Int) * 168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125) * (13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000 : Int) = (-667294702780206153786050976200940615457795939679679544002734828576252067933304448518091905975045196005732919432690901651259701215879157352769408937573365883 : Int) * 168247735928515110405652243681657012688588096181112669668272867920427908395806467526432495470377028216279859106835524218676454736328125 * 1258624086494696372968787448131462292036160946382779432989825445725317185494241094094888634244370287080794838670760107313755001090465156526872985600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) / ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2))))) = N3.frac (-667294702780206153786050976200940615457795939679679544002734828576252067933304448518091905975045196005732919432690901651259701215879157352769408937573365883) (13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047774209314 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-667294702780206153786050976200940615457795939679679544002734828576252067933304448518091905975045196005732919432690901651259701215879157352769408937573365883 : Int) * 1047774209314 + (1 : Int) * 13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000) * (13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000 : Int) = (-667294702766992557928880387071174111591981274452954188016215397095264947722609766975039606974884033334246062783939519531993939450023498829381914537573365883 : Int) * 13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000 * 1047774209314 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) / ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2))))) + ((q11EdgeS000G038082F01LogUp - q11EdgeS000G038082F01LogDown) / q11EdgeS000G038082F01LogDown)) = N3.frac (-667294702766992557928880387071174111591981274452954188016215397095264947722609766975039606974884033334246062783939519531993939450023498829381914537573365883) (13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G038082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-667294702766992557928880387071174111591981274452954188016215397095264947722609766975039606974884033334246062783939519531993939450023498829381914537573365883 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000) * (135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000 : Int) = (368347868384111042354616388249952719024137865199864361912597339972112324558051419942715505370811273405745486952475128840700487219974264554672695379355390789875079773 : Int) * 13844864951441660102656661929446085212397770410210573762888079902978489040436652035043774976688073157888743225378361180451305011995116721795602841600000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) / ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2))))) + ((q11EdgeS000G038082F01LogUp - q11EdgeS000G038082F01LogDown) / q11EdgeS000G038082F01LogDown)) + ((q11EdgeS000G038082F01LogK : Rat) * L2.hi)) = N3.frac (368347868384111042354616388249952719024137865199864361912597339972112324558051419942715505370811273405745486952475128840700487219974264554672695379355390789875079773) (135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995499285502 : Int) * 135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000 ≤ (368347868383982003331533783604750028056088853367867354799536099371582565324362133568695523616619357692782661166322428139986713924388195834816552335142303025332282787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51480549221013237189053451495506460182949852094820276394806195100864890784014589004993406451458083807940033767862504294227378159197952652005119980547610416315891712 rfl
  have hInt115 : (368347868383982003331533783604750028056088853367867354799536099371582565324362133568695523616619357692782661166322428139986713924388195834816552335142303025332282787 : Int) * 1099511627776 < ((2995499285502 : Int)+1) * 135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83723210070409224750953012659240465719372124567392358008397710201659416251499591024730958555261380624567224292473054108617397348566859084280064019452389583684108287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) / ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2))))) + ((q11EdgeS000G038082F01LogK : Rat) * L2.lo))) = N3.frac (2995499285502) 1099511627776 := root129_rdn_cert (2995499285502 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995499285504 : Int)-1) * 135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000 < (368347868384111042354616388249952719024137865199864361912597339972112324558051419942715505370811273405745486952475128840700487219974264554672695379355390789875079773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58156696245770246005716683075821740627941007074822765054057632761414222659027304276642198504286783284895603647863627184261016729057512011552000976147340909082574847 rfl
  have hInt119 : (368347868384111042354616388249952719024137865199864361912597339972112324558051419942715505370811273405745486952475128840700487219974264554672695379355390789875079773 : Int) * 1099511627776 ≤ (2995499285504 : Int) * 135203759291422461940006464154746925902321976662212634403203905302524307035514180029724365006719464432507258060335558402844775507764811736285184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77047063045652215934289781078925185274380969587389869349146272541110084376486875753082166502432681147611654412471931218583758778707299724733183023852659090917425152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) / ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2))))) + ((q11EdgeS000G038082F01LogUp - q11EdgeS000G038082F01LogDown) / q11EdgeS000G038082F01LogDown)) + ((q11EdgeS000G038082F01LogK : Rat) * L2.hi))) = N3.frac (2995499285504) 1099511627776 := root129_rup_cert (2995499285504 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G038082F01LogPositive.lo = N3.frac (1497749642751) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G038082F01LogPositive.hi = N3.frac (2925292271) (1073741824) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995499285502 : Int) * 549755813888 = (1497749642751 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) / ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2))))) + ((q11EdgeS000G038082F01LogK : Rat) * L2.lo))) = q11EdgeS000G038082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995499285504 : Int) * 1073741824 = (2925292271 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G038082F01LogY * q11EdgeS000G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F01LogY) * q11EdgeS000G038082F01LogP6) / ((1 : Rat) - (q11EdgeS000G038082F01LogY ^ 2))))) + ((q11EdgeS000G038082F01LogUp - q11EdgeS000G038082F01LogDown) / q11EdgeS000G038082F01LogDown)) + ((q11EdgeS000G038082F01LogK : Rat) * L2.hi))) = q11EdgeS000G038082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G038082F01LogValue : QI := ⟨((1497749642751 : Rat) / 549755813888), ((2925292271 : Rat) / 1073741824)⟩
theorem q11EdgeS000G038082F01LogValue_exact : logI q11EdgeS000G038082F01LogArgument = q11EdgeS000G038082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082F01LogArgument q11EdgeS000G038082F01LogK q11EdgeS000G038082F01LogPositive q11EdgeS000G038082F01LogValue q11EdgeS000G038082F01LogK_exact q11EdgeS000G038082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F01LogArgument = N3.frac (1491576034588762302215227764792615627662681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (1491576034588762302215227764792615627662681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1491576034588762302215227764792615627662680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082F01LogPositive.lo = N3.frac (1497749642751) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G038082F01LogPositive.hi = N3.frac (2925292271) (1073741824) := rfl
  have hBridge11 : q11EdgeS000G038082F01LogValue.lo = N3.frac (1497749642751) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G038082F01LogValue.hi = N3.frac (2925292271) (1073741824) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497749642751 : Int) * 549755813888 = (1497749642751 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G038082F01LogPositive.lo = q11EdgeS000G038082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2925292271 : Int) * 1073741824 = (2925292271 : Int) * 1073741824 := rfl
  have hBridge20 : q11EdgeS000G038082F01LogPositive.hi = q11EdgeS000G038082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082F01AtanMagnitude : Rat := ((1221118021563886620709 : Rat) / 21137928012500000000)
def q11EdgeS000G038082F01AtanReduced : Rat := ((21137928012500000000 : Rat) / 1221118021563886620709)
def q11EdgeS000G038082F01AtanRatio : Rat := ((21137928012500000000 : Rat) / 1221118021563886620709)
def q11EdgeS000G038082F01AtanDown : Rat := ((19032883985 : Rat) / 1099511627776)
def q11EdgeS000G038082F01AtanUp : Rat := ((9516441993 : Rat) / 549755813888)
def q11EdgeS000G038082F01AtanIndex : Nat := 0
theorem q11EdgeS000G038082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082F01AtanArgument = q11EdgeS000G038082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082F01AtanArgument = N3.frac (1221118021563886620709) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (1221118021563886620709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221118021563886620709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082F01AtanMagnitude = N3.frac (1221118021563886620709) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221118021563886620709 : Int) * 21137928012500000000 = (1221118021563886620709 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082F01AtanArgument = q11EdgeS000G038082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082F01AtanMagnitude = q11EdgeS000G038082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G038082F01AtanMagnitude = N3.frac (1221118021563886620709) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (1221118021563886620709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1199980093551386620708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1221118021563886620709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1221118021563886620709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (1221118021563886620709 : Int) = (21137928012500000000 : Int) * 1 * (1221118021563886620709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082F01AtanMagnitude) = N3.frac (21137928012500000000) (1221118021563886620709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082F01AtanReduced = N3.frac (21137928012500000000) (1221118021563886620709) := rfl
  have hInt14 : (1221118021563886620709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1221118021563886620709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 1221118021563886620709 = (21137928012500000000 : Int) * 1221118021563886620709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082F01AtanMagnitude) = q11EdgeS000G038082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082F01AtanIndex_exact : atIdx q11EdgeS000G038082F01AtanReduced = q11EdgeS000G038082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G038082F01AtanReduced = N3.frac (21137928012500000000) (1221118021563886620709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1221118021563886620709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1221118021563886620708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21137928012500000000 : Int) * 8 < (1 : Int) * 1221118021563886620709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1052014597463886620708 rfl
  have hBridge13 : q11EdgeS000G038082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082F01AtanIndex]
theorem q11EdgeS000G038082F01AtanRatio_exact : (q11EdgeS000G038082F01AtanReduced - (q11EdgeS000G038082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082F01AtanReduced * ((q11EdgeS000G038082F01AtanIndex : Rat) / 4)) = q11EdgeS000G038082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G038082F01AtanReduced = N3.frac (21137928012500000000) (1221118021563886620709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1221118021563886620709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1221118021563886620709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 1 - (0 : Int) * 1221118021563886620709) * (1221118021563886620709 : Int) = (21137928012500000000 : Int) * 1221118021563886620709 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082F01AtanReduced - ((q11EdgeS000G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (21137928012500000000) (1221118021563886620709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1221118021563886620709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1221118021563886620709 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082F01AtanReduced * ((q11EdgeS000G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082F01AtanReduced * ((q11EdgeS000G038082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1221118021563886620709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1221118021563886620709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21137928012500000000 : Int) * 1 * (1221118021563886620709 : Int) = (21137928012500000000 : Int) * 1221118021563886620709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082F01AtanReduced - ((q11EdgeS000G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082F01AtanReduced * ((q11EdgeS000G038082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21137928012500000000) (1221118021563886620709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082F01AtanRatio = N3.frac (21137928012500000000) (1221118021563886620709) := rfl
  have hInt35 : (1221118021563886620709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1221118021563886620709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21137928012500000000 : Int) * 1221118021563886620709 = (21137928012500000000 : Int) * 1221118021563886620709 := rfl
  have hBridge38 : ((q11EdgeS000G038082F01AtanReduced - ((q11EdgeS000G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082F01AtanReduced * ((q11EdgeS000G038082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082F01AtanDown_exact : rdn q11EdgeS000G038082F01AtanRatio = q11EdgeS000G038082F01AtanDown := by
  have hBridge1 : q11EdgeS000G038082F01AtanRatio = N3.frac (21137928012500000000) (1221118021563886620709) := rfl
  have hInt2 : 0 < (1221118021563886620709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19032883985 : Int) * 1221118021563886620709 ≤ (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417601157551904554635 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 < ((19032883985 : Int)+1) * 1221118021563886620709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803516864011982066073 rfl
  have hBridge5 : (rdn q11EdgeS000G038082F01AtanRatio) = N3.frac (19032883985) 1099511627776 := root129_rdn_cert (19032883985 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19032883985 : Int) * 1099511627776 = (19032883985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082F01AtanRatio) = q11EdgeS000G038082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082F01AtanUp_exact : rup q11EdgeS000G038082F01AtanRatio = q11EdgeS000G038082F01AtanUp := by
  have hBridge1 : q11EdgeS000G038082F01AtanRatio = N3.frac (21137928012500000000) (1221118021563886620709) := rfl
  have hInt2 : 0 < (1221118021563886620709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19032883986 : Int)-1) * 1221118021563886620709 < (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417601157551904554634 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 ≤ (19032883986 : Int) * 1221118021563886620709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 803516864011982066074 rfl
  have hBridge5 : (rup q11EdgeS000G038082F01AtanRatio) = N3.frac (19032883986) 1099511627776 := root129_rup_cert (19032883986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082F01AtanUp = N3.frac (9516441993) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19032883986 : Int) * 549755813888 = (9516441993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082F01AtanRatio) = q11EdgeS000G038082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082F01AtanH0 : Rat := ((1789320458449389772414719419203458073467026797873815522178592188568839751270337429047785359798612341503837847514144093258593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G038082F01AtanH1 : Rat := ((493324314522998868604747973053632414309790337410166500016995120798498286878989684570131231740455871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G038082F01AtanH2 : Rat := ((1224163009127655385028261027862281286958009188910047475783824549019942505893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G038082F01AtanH3 : Rat := ((144654949430223201083438513677681617605384345484799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G038082F01AtanH4 : Rat := ((13294923759705842696445911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G038082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082F01AtanP1 : Rat := ((362250672786469480225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G038082F01AtanP2 : Rat := ((131225549934249780056528165725381666050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G038082F01AtanP3 : Rat := ((47536543750456428690358733467325153599432071258579572286390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G038082F01AtanP4 : Rat := ((17220144955546282454916970698223637512734012204185964764147818148630449685062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G038082F01AtanP5 : Rat := ((6238009095627169398983122832885408835835804003671297345685810908974675532497432050588176536279775390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G038082F01AtanP6 : Rat := ((2259722991739058147316194600477565307702974706096625058798840517853948894368100452331185426495320121281464556644590087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G038082F01AtanH6_exact : hsum (-q11EdgeS000G038082F01AtanDown ^ 2) 6 0 = q11EdgeS000G038082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge8 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (-362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082F01AtanH5_exact : hsum (-q11EdgeS000G038082F01AtanDown ^ 2) 5 1 = q11EdgeS000G038082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge8 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (-362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-362250672786469480225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH6)) = q11EdgeS000G038082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F01AtanDown ^ 2) 5 0 q11EdgeS000G038082F01AtanH6 q11EdgeS000G038082F01AtanH5 q11EdgeS000G038082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d9783ea5699b55e2 : q11EdgeS000G038082F01AtanH4 = N3.frac (13294923759705842696445911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanH4_exact : hsum (-q11EdgeS000G038082F01AtanDown ^ 2) 4 2 = q11EdgeS000G038082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge8 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (-362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F01AtanH4 = N3.frac (13294923759705842696445911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9783ea5699b55e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-362250672786469480225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-362250672786469480225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH5) = N3.frac (-362250672786469480225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-362250672786469480225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294923759705842696445911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH5)) = N3.frac (13294923759705842696445911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294923759705842696445911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294923759705842696445911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH5)) = q11EdgeS000G038082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F01AtanDown ^ 2) 4 1 q11EdgeS000G038082F01AtanH5 q11EdgeS000G038082F01AtanH4 q11EdgeS000G038082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f81954dbccd60552 : q11EdgeS000G038082F01AtanH3 = N3.frac (144654949430223201083438513677681617605384345484799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanH3_exact : hsum (-q11EdgeS000G038082F01AtanDown ^ 2) 3 3 = q11EdgeS000G038082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge8 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (-362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F01AtanH3 = N3.frac (144654949430223201083438513677681617605384345484799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f81954dbccd60552
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F01AtanH4 = N3.frac (13294923759705842696445911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9783ea5699b55e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-362250672786469480225 : Int) * (13294923759705842696445911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4816095076598259818040680175771620078996609975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH4) = N3.frac (-4816095076598259818040680175771620078996609975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4816095076598259818040680175771620078996609975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144654949430223201083438513677681617605384345484799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH4)) = N3.frac (144654949430223201083438513677681617605384345484799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144654949430223201083438513677681617605384345484799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144654949430223201083438513677681617605384345484799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH4)) = q11EdgeS000G038082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F01AtanDown ^ 2) 3 2 q11EdgeS000G038082F01AtanH4 q11EdgeS000G038082F01AtanH3 q11EdgeS000G038082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f1be167871d5fa9d : q11EdgeS000G038082F01AtanH2 = N3.frac (1224163009127655385028261027862281286958009188910047475783824549019942505893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanH2_exact : hsum (-q11EdgeS000G038082F01AtanDown ^ 2) 2 4 = q11EdgeS000G038082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge8 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (-362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F01AtanH2 = N3.frac (1224163009127655385028261027862281286958009188910047475783824549019942505893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1be167871d5fa9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F01AtanH3 = N3.frac (144654949430223201083438513677681617605384345484799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f81954dbccd60552
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-362250672786469480225 : Int) * (144654949430223201083438513677681617605384345484799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-52401352752991074592828030512248902087430324951292438889709695168599775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH3) = N3.frac (-52401352752991074592828030512248902087430324951292438889709695168599775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-52401352752991074592828030512248902087430324951292438889709695168599775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224163009127655385028261027862281286958009188910047475783824549019942505893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH3)) = N3.frac (1224163009127655385028261027862281286958009188910047475783824549019942505893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224163009127655385028261027862281286958009188910047475783824549019942505893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224163009127655385028261027862281286958009188910047475783824549019942505893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH3)) = q11EdgeS000G038082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F01AtanDown ^ 2) 2 3 q11EdgeS000G038082F01AtanH3 q11EdgeS000G038082F01AtanH2 q11EdgeS000G038082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0d379bfde238d2ce : q11EdgeS000G038082F01AtanH1 = N3.frac (493324314522998868604747973053632414309790337410166500016995120798498286878989684570131231740455871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanH1_exact : hsum (-q11EdgeS000G038082F01AtanDown ^ 2) 1 5 = q11EdgeS000G038082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge8 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (-362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F01AtanH1 = N3.frac (493324314522998868604747973053632414309790337410166500016995120798498286878989684570131231740455871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d379bfde238d2ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F01AtanH2 = N3.frac (1224163009127655385028261027862281286958009188910047475783824549019942505893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1be167871d5fa9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-362250672786469480225 : Int) * (1224163009127655385028261027862281286958009188910047475783824549019942505893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-88690774731360428502041071534124163434407254220289840771490608434469776338282485173010341893185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH2) = N3.frac (-88690774731360428502041071534124163434407254220289840771490608434469776338282485173010341893185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-88690774731360428502041071534124163434407254220289840771490608434469776338282485173010341893185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493324314522998868604747973053632414309790337410166500016995120798498286878989684570131231740455871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH2)) = N3.frac (493324314522998868604747973053632414309790337410166500016995120798498286878989684570131231740455871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493324314522998868604747973053632414309790337410166500016995120798498286878989684570131231740455871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493324314522998868604747973053632414309790337410166500016995120798498286878989684570131231740455871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH2)) = q11EdgeS000G038082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F01AtanDown ^ 2) 1 4 q11EdgeS000G038082F01AtanH2 q11EdgeS000G038082F01AtanH1 q11EdgeS000G038082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f31eb13d1afc62c1 : q11EdgeS000G038082F01AtanH0 = N3.frac (1789320458449389772414719419203458073467026797873815522178592188568839751270337429047785359798612341503837847514144093258593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanH0_exact : hsum (-q11EdgeS000G038082F01AtanDown ^ 2) 0 6 = q11EdgeS000G038082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge8 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (-362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F01AtanH0 = N3.frac (1789320458449389772414719419203458073467026797873815522178592188568839751270337429047785359798612341503837847514144093258593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f31eb13d1afc62c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F01AtanH1 = N3.frac (493324314522998868604747973053632414309790337410166500016995120798498286878989684570131231740455871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d379bfde238d2ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-362250672786469480225 : Int) * (493324314522998868604747973053632414309790337410166500016995120798498286878989684570131231740455871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-178707064837880216832566994629155443459316556836372213054745513829050787333518830558870024523175681243050662969919650975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH1) = N3.frac (-178707064837880216832566994629155443459316556836372213054745513829050787333518830558870024523175681243050662969919650975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-178707064837880216832566994629155443459316556836372213054745513829050787333518830558870024523175681243050662969919650975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789320458449389772414719419203458073467026797873815522178592188568839751270337429047785359798612341503837847514144093258593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH1)) = N3.frac (1789320458449389772414719419203458073467026797873815522178592188568839751270337429047785359798612341503837847514144093258593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789320458449389772414719419203458073467026797873815522178592188568839751270337429047785359798612341503837847514144093258593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789320458449389772414719419203458073467026797873815522178592188568839751270337429047785359798612341503837847514144093258593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082F01AtanDown ^ 2)) * q11EdgeS000G038082F01AtanH1)) = q11EdgeS000G038082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F01AtanDown ^ 2) 0 5 q11EdgeS000G038082F01AtanH1 q11EdgeS000G038082F01AtanH0 q11EdgeS000G038082F01AtanH1_exact hBridge33
theorem q11EdgeS000G038082F01AtanP0_exact : (q11EdgeS000G038082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G038082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe4fb74050437e2d : q11EdgeS000G038082F01AtanP1 = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanP1_exact : (q11EdgeS000G038082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G038082F01AtanP1 = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe4fb74050437e2d
  have hBridge2 : q11EdgeS000G038082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge10 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (362250672786469480225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F01AtanP0 * (q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (362250672786469480225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (362250672786469480225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F01AtanP0 * (q11EdgeS000G038082F01AtanDown ^ 2)) = q11EdgeS000G038082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01AtanDown ^ 2) 0 q11EdgeS000G038082F01AtanP0 q11EdgeS000G038082F01AtanP1 q11EdgeS000G038082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2da21968c631c8b6 : q11EdgeS000G038082F01AtanP2 = N3.frac (131225549934249780056528165725381666050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanP2_exact : (q11EdgeS000G038082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G038082F01AtanP2 = N3.frac (131225549934249780056528165725381666050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2da21968c631c8b6
  have hBridge2 : q11EdgeS000G038082F01AtanP1 = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe4fb74050437e2d
  have hBridge3 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge10 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (362250672786469480225 : Int) * (362250672786469480225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (131225549934249780056528165725381666050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F01AtanP1 * (q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (131225549934249780056528165725381666050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131225549934249780056528165725381666050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (131225549934249780056528165725381666050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F01AtanP1 * (q11EdgeS000G038082F01AtanDown ^ 2)) = q11EdgeS000G038082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01AtanDown ^ 2) 1 q11EdgeS000G038082F01AtanP1 q11EdgeS000G038082F01AtanP2 q11EdgeS000G038082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4b8d88e18ffec2f1 : q11EdgeS000G038082F01AtanP3 = N3.frac (47536543750456428690358733467325153599432071258579572286390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanP3_exact : (q11EdgeS000G038082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G038082F01AtanP3 = N3.frac (47536543750456428690358733467325153599432071258579572286390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b8d88e18ffec2f1
  have hBridge2 : q11EdgeS000G038082F01AtanP2 = N3.frac (131225549934249780056528165725381666050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2da21968c631c8b6
  have hBridge3 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge10 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131225549934249780056528165725381666050625 : Int) * (362250672786469480225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (47536543750456428690358733467325153599432071258579572286390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F01AtanP2 * (q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (47536543750456428690358733467325153599432071258579572286390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47536543750456428690358733467325153599432071258579572286390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (47536543750456428690358733467325153599432071258579572286390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F01AtanP2 * (q11EdgeS000G038082F01AtanDown ^ 2)) = q11EdgeS000G038082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01AtanDown ^ 2) 2 q11EdgeS000G038082F01AtanP2 q11EdgeS000G038082F01AtanP3 q11EdgeS000G038082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb377177754312a0 : q11EdgeS000G038082F01AtanP4 = N3.frac (17220144955546282454916970698223637512734012204185964764147818148630449685062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanP4_exact : (q11EdgeS000G038082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G038082F01AtanP4 = N3.frac (17220144955546282454916970698223637512734012204185964764147818148630449685062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb377177754312a0
  have hBridge2 : q11EdgeS000G038082F01AtanP3 = N3.frac (47536543750456428690358733467325153599432071258579572286390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b8d88e18ffec2f1
  have hBridge3 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge10 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47536543750456428690358733467325153599432071258579572286390625 : Int) * (362250672786469480225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17220144955546282454916970698223637512734012204185964764147818148630449685062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F01AtanP3 * (q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (17220144955546282454916970698223637512734012204185964764147818148630449685062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17220144955546282454916970698223637512734012204185964764147818148630449685062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17220144955546282454916970698223637512734012204185964764147818148630449685062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F01AtanP3 * (q11EdgeS000G038082F01AtanDown ^ 2)) = q11EdgeS000G038082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01AtanDown ^ 2) 3 q11EdgeS000G038082F01AtanP3 q11EdgeS000G038082F01AtanP4 q11EdgeS000G038082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_35c0ef81dcaecec3 : q11EdgeS000G038082F01AtanP5 = N3.frac (6238009095627169398983122832885408835835804003671297345685810908974675532497432050588176536279775390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanP5_exact : (q11EdgeS000G038082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G038082F01AtanP5 = N3.frac (6238009095627169398983122832885408835835804003671297345685810908974675532497432050588176536279775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35c0ef81dcaecec3
  have hBridge2 : q11EdgeS000G038082F01AtanP4 = N3.frac (17220144955546282454916970698223637512734012204185964764147818148630449685062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb377177754312a0
  have hBridge3 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge10 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17220144955546282454916970698223637512734012204185964764147818148630449685062890625 : Int) * (362250672786469480225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6238009095627169398983122832885408835835804003671297345685810908974675532497432050588176536279775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F01AtanP4 * (q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (6238009095627169398983122832885408835835804003671297345685810908974675532497432050588176536279775390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6238009095627169398983122832885408835835804003671297345685810908974675532497432050588176536279775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6238009095627169398983122832885408835835804003671297345685810908974675532497432050588176536279775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F01AtanP4 * (q11EdgeS000G038082F01AtanDown ^ 2)) = q11EdgeS000G038082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01AtanDown ^ 2) 4 q11EdgeS000G038082F01AtanP4 q11EdgeS000G038082F01AtanP5 q11EdgeS000G038082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0654b90365e135de : q11EdgeS000G038082F01AtanP6 = N3.frac (2259722991739058147316194600477565307702974706096625058798840517853948894368100452331185426495320121281464556644590087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanP6_exact : (q11EdgeS000G038082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G038082F01AtanP6 = N3.frac (2259722991739058147316194600477565307702974706096625058798840517853948894368100452331185426495320121281464556644590087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0654b90365e135de
  have hBridge2 : q11EdgeS000G038082F01AtanP5 = N3.frac (6238009095627169398983122832885408835835804003671297345685810908974675532497432050588176536279775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35c0ef81dcaecec3
  have hBridge3 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19032883985 : Int) * (19032883985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (362250672786469480225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F01AtanDown ^ 2) = (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanDown) := pow_two q11EdgeS000G038082F01AtanDown
  have hBridge10 : (q11EdgeS000G038082F01AtanDown ^ 2) = N3.frac (362250672786469480225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6238009095627169398983122832885408835835804003671297345685810908974675532497432050588176536279775390625 : Int) * (362250672786469480225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2259722991739058147316194600477565307702974706096625058798840517853948894368100452331185426495320121281464556644590087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F01AtanP5 * (q11EdgeS000G038082F01AtanDown ^ 2)) = N3.frac (2259722991739058147316194600477565307702974706096625058798840517853948894368100452331185426495320121281464556644590087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2259722991739058147316194600477565307702974706096625058798840517853948894368100452331185426495320121281464556644590087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2259722991739058147316194600477565307702974706096625058798840517853948894368100452331185426495320121281464556644590087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F01AtanP5 * (q11EdgeS000G038082F01AtanDown ^ 2)) = q11EdgeS000G038082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F01AtanDown ^ 2) 5 q11EdgeS000G038082F01AtanP5 q11EdgeS000G038082F01AtanP6 q11EdgeS000G038082F01AtanP5_exact hBridge19
def q11EdgeS000G038082F01AtanSeries : QI := ⟨((535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115 : Rat) / (9009 * 2 ^ 520)), ((535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G038082F01AtanShifted : QI := ⟨((535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115 : Rat) / (9009 * 2 ^ 520)), ((535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G038082F01AtanPositive : QI := ⟨((4581231639368069343017542220788101874632311160248398303440012927703379235220361274237429573143165261355427807648160799472732651623119331215123648774971451364273899687395999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4581231639370751440723809462251756098637661501558968658424180952434646648446732694713740648861185099234940584566891937927622522855511652007936805169793940646128786557988749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G038082F01AtanValue : QI := ⟨((854038921449 : Rat) / 549755813888), ((427019460725 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_19276342fa3fabbf : q11EdgeS000G038082F01AtanSeries.lo = N3.frac (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de3ef5195450ab31 : q11EdgeS000G038082F01AtanSeries.hi = N3.frac (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanSeries_exact : atser q11EdgeS000G038082F01AtanRatio = q11EdgeS000G038082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082F01AtanRatio q11EdgeS000G038082F01AtanDown q11EdgeS000G038082F01AtanUp q11EdgeS000G038082F01AtanH0 q11EdgeS000G038082F01AtanP6 q11EdgeS000G038082F01AtanSeries
    q11EdgeS000G038082F01AtanDown_exact q11EdgeS000G038082F01AtanUp_exact q11EdgeS000G038082F01AtanH0_exact q11EdgeS000G038082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F01AtanDown = N3.frac (19032883985) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082F01AtanUp = N3.frac (9516441993) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G038082F01AtanH0 = N3.frac (1789320458449389772414719419203458073467026797873815522178592188568839751270337429047785359798612341503837847514144093258593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f31eb13d1afc62c1
  have hBridge7 : q11EdgeS000G038082F01AtanP6 = N3.frac (2259722991739058147316194600477565307702974706096625058798840517853948894368100452331185426495320121281464556644590087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0654b90365e135de
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19032883985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19032883985 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (19032883985 : Int) * (1789320458449389772414719419203458073467026797873815522178592188568839751270337429047785359798612341503837847514144093258593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (34055928697654248532414908012025998623109527766818375502917339575657970171984588658869667774228471659831746183988825173563821173333105 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanH0) = N3.frac (34055928697654248532414908012025998623109527766818375502917339575657970171984588658869667774228471659831746183988825173563821173333105) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19032883985 : Int) * (2259722991739058147316194600477565307702974706096625058798840517853948894368100452331185426495320121281464556644590087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (43009045540006607111038170942572926096771544420526536944162135028831530480627075794045475020008173013786244437505944020703218994140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanP6) = N3.frac (43009045540006607111038170942572926096771544420526536944162135028831530480627075794045475020008173013786244437505944020703218994140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (43009045540006607111038170942572926096771544420526536944162135028831530480627075794045475020008173013786244437505944020703218994140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (43009045540006607111038170942572926096771544420526536944162135028831530480627075794045475020008173013786244437505944020703218994140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanP6) / (13 : Rat)) = N3.frac (43009045540006607111038170942572926096771544420526536944162135028831530480627075794045475020008173013786244437505944020703218994140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((34055928697654248532414908012025998623109527766818375502917339575657970171984588658869667774228471659831746183988825173563821173333105 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (43009045540006607111038170942572926096771544420526536944162135028831530480627075794045475020008173013786244437505944020703218994140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanH0) - ((q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanP6) / (13 : Rat))) = N3.frac (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((34055928697654248532414908012025998623109527766818375502917339575657970171984588658869667774228471659831746183988825173563821173333105 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (43009045540006607111038170942572926096771544420526536944162135028831530480627075794045475020008173013786244437505944020703218994140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (535224189676137430757250812801612182358764177668233529781059800053056415579235031228546391077373750352197591502092147146927138310503234052008830071527273287365 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanH0) + ((q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanP6) / (13 : Rat))) = N3.frac (535224189676137430757250812801612182358764177668233529781059800053056415579235031228546391077373750352197591502092147146927138310503234052008830071527273287365) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9516441993 : Int) * 1099511627776 - (19032883985 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G038082F01AtanUp - q11EdgeS000G038082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((535224189676137430757250812801612182358764177668233529781059800053056415579235031228546391077373750352197591502092147146927138310503234052008830071527273287365 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanH0) + ((q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G038082F01AtanUp - q11EdgeS000G038082F01AtanDown)) = N3.frac (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082F01AtanSeries.lo = N3.frac (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19276342fa3fabbf
  have hBridge52 : q11EdgeS000G038082F01AtanSeries.hi = N3.frac (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de3ef5195450ab31
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanH0) - ((q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanP6) / (13 : Rat))) = q11EdgeS000G038082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanH0) + ((q11EdgeS000G038082F01AtanDown * q11EdgeS000G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G038082F01AtanUp - q11EdgeS000G038082F01AtanDown)) = q11EdgeS000G038082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_07b1024c15ce1f1f : q11EdgeS000G038082F01AtanShifted.lo = N3.frac (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99ca5e02241471d3 : q11EdgeS000G038082F01AtanShifted.hi = N3.frac (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanShifted_exact : atanS q11EdgeS000G038082F01AtanReduced = q11EdgeS000G038082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082F01AtanReduced q11EdgeS000G038082F01AtanRatio q11EdgeS000G038082F01AtanIndex q11EdgeS000G038082F01AtanSeries q11EdgeS000G038082F01AtanShifted
    q11EdgeS000G038082F01AtanIndex_exact q11EdgeS000G038082F01AtanRatio_exact q11EdgeS000G038082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F01AtanSeries.lo = N3.frac (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19276342fa3fabbf
  have hBridge5 : q11EdgeS000G038082F01AtanSeries.hi = N3.frac (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de3ef5195450ab31
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082F01AtanSeries.lo) = N3.frac (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082F01AtanSeries.hi) = N3.frac (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082F01AtanShifted.lo = N3.frac (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07b1024c15ce1f1f
  have hBridge17 : q11EdgeS000G038082F01AtanShifted.hi = N3.frac (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99ca5e02241471d3
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082F01AtanSeries.lo) = q11EdgeS000G038082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082F01AtanSeries.hi) = q11EdgeS000G038082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a010c2d8c578d72d : q11EdgeS000G038082F01AtanPositive.lo = N3.frac (4581231639368069343017542220788101874632311160248398303440012927703379235220361274237429573143165261355427807648160799472732651623119331215123648774971451364273899687395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2283573b30b3e5f1 : q11EdgeS000G038082F01AtanPositive.hi = N3.frac (4581231639370751440723809462251756098637661501558968658424180952434646648446732694713740648861185099234940584566891937927622522855511652007936805169793940646128786557988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F01AtanPositive_exact : atanP q11EdgeS000G038082F01AtanMagnitude = q11EdgeS000G038082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082F01AtanMagnitude q11EdgeS000G038082F01AtanReduced q11EdgeS000G038082F01AtanShifted q11EdgeS000G038082F01AtanPositive
    q11EdgeS000G038082F01AtanReduced_exact q11EdgeS000G038082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F01AtanMagnitude = N3.frac (1221118021563886620709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (1221118021563886620709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1199980093551386620708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082F01AtanShifted.lo = N3.frac (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07b1024c15ce1f1f
  have hBridge24 : q11EdgeS000G038082F01AtanShifted.hi = N3.frac (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99ca5e02241471d3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (535224189704261263447047586814128991801970812916722650448328525151146560628500005223573659549037588034696590670271027969399890576168324864903538233851641482949 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4581231639368069343017542220788101874632311160248398303440012927703379235220361274237429573143165261355427807648160799472732651623119331215123648774971451364273899687395999307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082F01AtanShifted.hi) = N3.frac (4581231639368069343017542220788101874632311160248398303440012927703379235220361274237429573143165261355427807648160799472732651623119331215123648774971451364273899687395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (535224189676137430757191202264493733201308278763307123705489674692489565799030422509396430576127601225147044473714415819130030575712850813596135410001394381115 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4581231639370751440723809462251756098637661501558968658424180952434646648446732694713740648861185099234940584566891937927622522855511652007936805169793940646128786557988749749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082F01AtanShifted.lo) = N3.frac (4581231639370751440723809462251756098637661501558968658424180952434646648446732694713740648861185099234940584566891937927622522855511652007936805169793940646128786557988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082F01AtanPositive.lo = N3.frac (4581231639368069343017542220788101874632311160248398303440012927703379235220361274237429573143165261355427807648160799472732651623119331215123648774971451364273899687395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a010c2d8c578d72d
  have hBridge46 : q11EdgeS000G038082F01AtanPositive.hi = N3.frac (4581231639370751440723809462251756098637661501558968658424180952434646648446732694713740648861185099234940584566891937927622522855511652007936805169793940646128786557988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2283573b30b3e5f1
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4581231639368069343017542220788101874632311160248398303440012927703379235220361274237429573143165261355427807648160799472732651623119331215123648774971451364273899687395999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4581231639368069343017542220788101874632311160248398303440012927703379235220361274237429573143165261355427807648160799472732651623119331215123648774971451364273899687395999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082F01AtanShifted.hi) = q11EdgeS000G038082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4581231639370751440723809462251756098637661501558968658424180952434646648446732694713740648861185099234940584566891937927622522855511652007936805169793940646128786557988749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4581231639370751440723809462251756098637661501558968658424180952434646648446732694713740648861185099234940584566891937927622522855511652007936805169793940646128786557988749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082F01AtanShifted.lo) = q11EdgeS000G038082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082F01AtanValue_exact : atanI q11EdgeS000G038082F01AtanArgument = q11EdgeS000G038082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082F01AtanArgument q11EdgeS000G038082F01AtanMagnitude q11EdgeS000G038082F01AtanPositive q11EdgeS000G038082F01AtanValue
    q11EdgeS000G038082F01AtanMagnitude_exact q11EdgeS000G038082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F01AtanArgument = N3.frac (1221118021563886620709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (1221118021563886620709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221118021563886620709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082F01AtanPositive.lo = N3.frac (4581231639368069343017542220788101874632311160248398303440012927703379235220361274237429573143165261355427807648160799472732651623119331215123648774971451364273899687395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a010c2d8c578d72d
  have hBridge10 : q11EdgeS000G038082F01AtanPositive.hi = N3.frac (4581231639370751440723809462251756098637661501558968658424180952434646648446732694713740648861185099234940584566891937927622522855511652007936805169793940646128786557988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2283573b30b3e5f1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708077842898 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4581231639368069343017542220788101874632311160248398303440012927703379235220361274237429573143165261355427807648160799472732651623119331215123648774971451364273899687395999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 817455687608837480994951672576200274561008710166148965417366601283752446308008870950067574764901244673700644607029054607911014110801699516905579611861694400112748749737951232 rfl
  have hInt13 : (4581231639368069343017542220788101874632311160248398303440012927703379235220361274237429573143165261355427807648160799472732651623119331215123648774971451364273899687395999307 : Int) * 1099511627776 < ((1708077842898 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2131541911044796729699930925295783801670964109114048103428130592234054490872962435544270451411505810503533169123489813364292812311386451084838090893407143999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G038082F01AtanPositive.lo) = N3.frac (1708077842898) 1099511627776 := root129_rdn_cert (1708077842898 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708077842900 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4581231639370751440723809462251756098637661501558968658424180952434646648446732694713740648861185099234940584566891937927622522855511652007936805169793940646128786557988749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 817455703827373848867765652045104505871424054498691477938327887838418007001165674913309470951211701200502537910102052178423001236977978814900837971172779705878453218101428223 rfl
  have hInt17 : (4581231639370751440723809462251756098637661501558968658424180952434646648446732694713740648861185099234940584566891937927622522855511652007936805169793940646128786557988749749 : Int) * 1099511627776 ≤ (1708077842900 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2131541894826260361827116945826879570360548764781505590907169305679388930179805631581028555225195353976731275820416815793780825185210171786842832534096058694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G038082F01AtanPositive.hi) = N3.frac (1708077842900) 1099511627776 := root129_rup_cert (1708077842900 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082F01AtanValue.lo = N3.frac (854038921449) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G038082F01AtanValue.hi = N3.frac (427019460725) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708077842898 : Int) * 549755813888 = (854038921449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082F01AtanPositive.lo) = q11EdgeS000G038082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708077842900 : Int) * 274877906944 = (427019460725 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082F01AtanPositive.hi) = q11EdgeS000G038082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082F01 : EV := ⟨⟨((1670225466263 : Rat) / 1099511627776), ((417556366567 : Rat) / 274877906944)⟩, ⟨((1497749642751 : Rat) / 1099511627776), ((2925292271 : Rat) / 2147483648)⟩, ⟨((854038921449 : Rat) / 549755813888), ((427019460725 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G038082F01AtU_exact : edge q11EdgeS000G038082F01U q11EdgeS000G038082Y = q11EdgeS000G038082F01 := by
  refine q11Edge082_exact q11EdgeS000G038082F01U q11EdgeS000G038082Y q11EdgeS000G038082F01LogArgument q11EdgeS000G038082F01AtanArgument q11EdgeS000G038082F01LogValue q11EdgeS000G038082F01AtanValue q11EdgeS000G038082F01
    q11EdgeS000G038082F01LogArgument_exact q11EdgeS000G038082F01AtanArgument_exact q11EdgeS000G038082F01LogValue_exact q11EdgeS000G038082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F01U = N3.frac (1221118021563886620709) (312772648958280205000) := rfl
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
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (1221118021563886620709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221118021563886620709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082F01LogValue.lo = N3.frac (1497749642751) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G038082F01LogValue.hi = N3.frac (2925292271) (1073741824) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497749642751 : Int) * (1099511627776 : Int) = (1497749642751 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.lo) = N3.frac (1497749642751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2925292271 : Int) * (2147483648 : Int) = (2925292271 : Int) * 2 * 1073741824 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.hi) = N3.frac (2925292271) (2147483648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082F01AtanValue.lo = N3.frac (854038921449) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G038082F01AtanValue.hi = N3.frac (427019460725) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497749642751 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398238014975 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.lo) - (1 : Rat)) = N3.frac (398238014975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13755886575197203956522758963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1221118021563886620709 : Int) * (398238014975 : Int) * (13755886575197203956522758963200 : Int) = (19451824678312058119084515484691 : Int) * 312772648958280205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.lo) - (1 : Rat))) = N3.frac (19451824678312058119084515484691) (13755886575197203956522758963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (854038921449 : Int) * (1074678638687281559103340544 : Int) = (112828832759138151188203125 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082F01AtanValue.lo) = N3.frac (112828832759138151188203125) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13755886575197203956522758963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13755886575197203956522758963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((19451824678312058119084515484691 : Int) * 1074678638687281559103340544 + (112828832759138151188203125 : Int) * 13755886575197203956522758963200) * (13755886575197203956522758963200 : Int) = (20896033737629026454293515484691 : Int) * 13755886575197203956522758963200 * 1074678638687281559103340544 := rfl
  have hBridge57 : ((q11EdgeS000G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F01AtanValue.lo)) = N3.frac (20896033737629026454293515484691) (13755886575197203956522758963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2925292271 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (777808623 : Int) * 2147483648 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.hi) - (1 : Rat)) = N3.frac (777808623) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (671674149179550974439587840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1221118021563886620709 : Int) * (777808623 : Int) * (671674149179550974439587840000 : Int) = (949796126873090958981790573707 : Int) * 312772648958280205000 * 2147483648 := rfl
  have hBridge67 : (q11EdgeS000G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.hi) - (1 : Rat))) = N3.frac (949796126873090958981790573707) (671674149179550974439587840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (427019460725 : Int) * (537339319343640779551670272 : Int) = (56414416379635131619140625 : Int) * 62554529791656041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082F01AtanValue.hi) = N3.frac (56414416379635131619140625) (537339319343640779551670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (671674149179550974439587840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (671674149179550974439587840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((949796126873090958981790573707 : Int) * 537339319343640779551670272 + (56414416379635131619140625 : Int) * 671674149179550974439587840000) * (671674149179550974439587840000 : Int) = (1020314147347634873505716354957 : Int) * 671674149179550974439587840000 * 537339319343640779551670272 := rfl
  have hBridge77 : ((q11EdgeS000G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F01AtanValue.hi)) = N3.frac (1020314147347634873505716354957) (671674149179550974439587840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13755886575197203956522758963200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1670225466263 : Int) * 13755886575197203956522758963200 ≤ (20896033737629026454293515484691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3011990129295405172180559855616 rfl
  have hInt80 : (20896033737629026454293515484691 : Int) * 1099511627776 < ((1670225466263 : Int)+1) * 13755886575197203956522758963200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10743896445901798784342199107583 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F01AtanValue.lo))) = N3.frac (1670225466263) 1099511627776 := root129_rdn_cert (1670225466263 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (671674149179550974439587840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1670225466268 : Int)-1) * 671674149179550974439587840000 < (1020314147347634873505716354957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173490926919245992413083205631 rfl
  have hInt84 : (1020314147347634873505716354957 : Int) * 1099511627776 ≤ (1670225466268 : Int) * 671674149179550974439587840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498183222260304982026504634368 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F01AtanValue.hi))) = N3.frac (1670225466268) 1099511627776 := root129_rup_cert (1670225466268 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082F01.g.lo = N3.frac (1670225466263) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1670225466263 : Int) * 1099511627776 = (1670225466263 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F01AtanValue.lo))) = q11EdgeS000G038082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082F01.g.hi = N3.frac (417556366567) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1670225466268 : Int) * 274877906944 = (417556366567 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F01AtanValue.hi))) = q11EdgeS000G038082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082F01.l.lo = N3.frac (1497749642751) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497749642751 : Int) * 1099511627776 = (1497749642751 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.lo) = q11EdgeS000G038082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082F01.l.hi = N3.frac (2925292271) (2147483648) := rfl
  have hInt102 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2925292271 : Int) * 2147483648 = (2925292271 : Int) * 2147483648 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F01LogValue.hi) = q11EdgeS000G038082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082F01.a.lo = N3.frac (854038921449) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854038921449 : Int) * 549755813888 = (854038921449 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G038082F01AtanValue.lo = q11EdgeS000G038082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082F01.a.hi = N3.frac (427019460725) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427019460725 : Int) * 274877906944 = (427019460725 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G038082F01AtanValue.hi = q11EdgeS000G038082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082F01_exact : edge (q11EdgeS000G038082X + frequencyEdge 1) q11EdgeS000G038082Y = q11EdgeS000G038082F01 := by
  rw [q11EdgeS000G038082F01U_exact]
  exact q11EdgeS000G038082F01AtU_exact

end Li2Lean.P0.Q11Data
end
