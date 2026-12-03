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
def q11EdgeS000G038082P08U : Rat := ((360993236928616056959 : Rat) / 312772648958280205000)
def q11EdgeS000G038082P08LogArgument : Rat := ((130762929108861559868863489890080732327681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082P08AtanArgument : Rat := ((360993236928616056959 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082P08U_exact : q11EdgeS000G038082X - pinnedEdge 8 = q11EdgeS000G038082P08U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 32 - (40 : Int) * 312772648958280205000) * (312772648958280205000 : Int) = (360993236928616056959 : Int) * 312772648958280205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G038082X - pinnedEdge 8) = N3.frac (360993236928616056959) (312772648958280205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082P08U = N3.frac (360993236928616056959) (312772648958280205000) := rfl
  have hInt9 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (360993236928616056959 : Int) * 312772648958280205000 = (360993236928616056959 : Int) * 312772648958280205000 := rfl
  have hBridge12 : (q11EdgeS000G038082X - pinnedEdge 8) = q11EdgeS000G038082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082P08LogArgument_exact : q11EdgeS000G038082P08U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082P08LogArgument := by
  have hBridge1 : q11EdgeS000G038082P08U = N3.frac (360993236928616056959) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (360993236928616056959 : Int) * (360993236928616056959 : Int) * (97826729936379579405966631294842025000000 : Int) = (130316117108199927668707239890080732327681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082P08U * q11EdgeS000G038082P08U) = N3.frac (130316117108199927668707239890080732327681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08U ^ 2) = (q11EdgeS000G038082P08U * q11EdgeS000G038082P08U) := pow_two q11EdgeS000G038082P08U
  have hBridge8 : (q11EdgeS000G038082P08U ^ 2) = N3.frac (130316117108199927668707239890080732327681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((130316117108199927668707239890080732327681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (130762929108861559868863489890080732327681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082P08U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (130762929108861559868863489890080732327681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082P08LogArgument = N3.frac (130762929108861559868863489890080732327681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130762929108861559868863489890080732327681 : Int) * 97826729936379579405966631294842025000000 = (130762929108861559868863489890080732327681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082P08U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082P08AtanArgument_exact : q11EdgeS000G038082P08U / q11EdgeS000G038082Y = q11EdgeS000G038082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G038082P08U = N3.frac (360993236928616056959) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (360993236928616056959 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (360993236928616056959 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082P08U / q11EdgeS000G038082Y) = N3.frac (360993236928616056959) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082P08AtanArgument = N3.frac (360993236928616056959) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (360993236928616056959 : Int) * 21137928012500000000 = (360993236928616056959 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082P08U / q11EdgeS000G038082Y) = q11EdgeS000G038082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082P08LogK : Int := 1
def q11EdgeS000G038082P08LogDown : Rat := ((91855876923 : Rat) / 137438953472)
def q11EdgeS000G038082P08LogUp : Rat := ((734847015385 : Rat) / 1099511627776)
def q11EdgeS000G038082P08LogY : Rat := ((-45583076549 : Rat) / 229294830395)
theorem q11EdgeS000G038082P08LogK_exact : logRed q11EdgeS000G038082P08LogArgument = q11EdgeS000G038082P08LogK := by
  have hBridge1 : q11EdgeS000G038082P08LogArgument = N3.frac (130762929108861559868863489890080732327681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11845639410408255958361021602483185017279 : Int) * 130762929108861559868863489890080732327681 + (15833816662171019049847114254422850555515 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082P08LogArgument.num = (130762929108861559868863489890080732327681 : Int) ∧ q11EdgeS000G038082P08LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (-11845639410408255958361021602483185017279) (15833816662171019049847114254422850555515) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 130762929108861559868863489890080732327681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (130762929108861559868863489890080732327681 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 130762929108861559868863489890080732327681 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97826729936379579405966631294842025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97826729936379579405966631294842025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97826729936379579405966631294842025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130762929108861559868863489890080732327681 : Int) * 1 * (97826729936379579405966631294842025000000 : Int) = (130762929108861559868863489890080732327681 : Int) * 97826729936379579405966631294842025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082P08LogArgument / pow2z (0 : Int)) = N3.frac (130762929108861559868863489890080732327681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt41 : (4 : Int) * 97826729936379579405966631294842025000000 < (130762929108861559868863489890080732327681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981867581066361982723944490874096983042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G038082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G038082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 130762929108861559868863489890080732327681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G038082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G038082P08LogDown_exact : rdn (q11EdgeS000G038082P08LogArgument / pow2z q11EdgeS000G038082P08LogK) = q11EdgeS000G038082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P08LogArgument = N3.frac (130762929108861559868863489890080732327681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195653459872759158811933262589684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130762929108861559868863489890080732327681 : Int) * 1 * (195653459872759158811933262589684050000000 : Int) = (130762929108861559868863489890080732327681 : Int) * 97826729936379579405966631294842025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P08LogArgument / pow2z q11EdgeS000G038082P08LogK) = N3.frac (130762929108861559868863489890080732327681) (195653459872759158811933262589684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195653459872759158811933262589684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734847015384 : Int) * 195653459872759158811933262589684050000000 ≤ (130762929108861559868863489890080732327681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191790539648951491155918547613256533267456 rfl
  have hInt18 : (130762929108861559868863489890080732327681 : Int) * 1099511627776 < ((734847015384 : Int)+1) * 195653459872759158811933262589684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3862920223807667656014714976427516732543 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082P08LogArgument / pow2z q11EdgeS000G038082P08LogK)) = N3.frac (734847015384) 1099511627776 := root129_rdn_cert (734847015384 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P08LogDown = N3.frac (91855876923) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734847015384 : Int) * 137438953472 = (91855876923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082P08LogArgument / pow2z q11EdgeS000G038082P08LogK)) = q11EdgeS000G038082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P08LogUp_exact : rup (q11EdgeS000G038082P08LogArgument / pow2z q11EdgeS000G038082P08LogK) = q11EdgeS000G038082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P08LogArgument = N3.frac (130762929108861559868863489890080732327681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195653459872759158811933262589684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130762929108861559868863489890080732327681 : Int) * 1 * (195653459872759158811933262589684050000000 : Int) = (130762929108861559868863489890080732327681 : Int) * 97826729936379579405966631294842025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P08LogArgument / pow2z q11EdgeS000G038082P08LogK) = N3.frac (130762929108861559868863489890080732327681) (195653459872759158811933262589684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195653459872759158811933262589684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734847015385 : Int)-1) * 195653459872759158811933262589684050000000 < (130762929108861559868863489890080732327681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191790539648951491155918547613256533267455 rfl
  have hInt18 : (130762929108861559868863489890080732327681 : Int) * 1099511627776 ≤ (734847015385 : Int) * 195653459872759158811933262589684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3862920223807667656014714976427516732544 rfl
  have hBridge19 : (rup (q11EdgeS000G038082P08LogArgument / pow2z q11EdgeS000G038082P08LogK)) = N3.frac (734847015385) 1099511627776 := root129_rup_cert (734847015385 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P08LogUp = N3.frac (734847015385) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734847015385 : Int) * 1099511627776 = (734847015385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082P08LogArgument / pow2z q11EdgeS000G038082P08LogK)) = q11EdgeS000G038082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P08LogY_exact : logCoordinate q11EdgeS000G038082P08LogDown = q11EdgeS000G038082P08LogY := by
  have hBridge1 : q11EdgeS000G038082P08LogDown = N3.frac (91855876923) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((91855876923 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-45583076549 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082P08LogDown - (1 : Rat)) = N3.frac (-45583076549) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((91855876923 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (229294830395 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082P08LogDown + (1 : Rat)) = N3.frac (229294830395) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-45583076549 : Int) * 137438953472 * (229294830395 : Int) = (-45583076549 : Int) * 137438953472 * (229294830395 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082P08LogDown - (1 : Rat)) / (q11EdgeS000G038082P08LogDown + (1 : Rat))) = N3.frac (-45583076549) (229294830395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082P08LogDown = ((q11EdgeS000G038082P08LogDown - (1 : Rat)) / (q11EdgeS000G038082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082P08LogDown = N3.frac (-45583076549) (229294830395) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt23 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-45583076549 : Int) * 229294830395 = (-45583076549 : Int) * 229294830395 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082P08LogDown = q11EdgeS000G038082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082P08LogH0 : Rat := ((282161279786541864921360596690475228012997278288891358784587788679552192698291792320074506723421303736418675944344988 : Rat) / 278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125)
def q11EdgeS000G038082P08LogH1 : Rat := ((1808159766186558266189343919918231714192098286847210520427031689007341102690054712626659314663 : Rat) / 5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125)
def q11EdgeS000G038082P08LogH2 : Rat := ((20729875842417855370739381714313212428450802423961311653454978728933088 : Rat) / 100716080179407370789889913759591730335034658800331270508244769500828125)
def q11EdgeS000G038082P08LogH3 : Rat := ((282344327675845933627413720148687784755827675263 : Rat) / 1915624082264600001874640005838323156245458833125)
def q11EdgeS000G038082P08LogH4 : Rat := ((597037663513637918160884 : Rat) / 5205035805341309769746475)
def q11EdgeS000G038082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P08LogP1 : Rat := ((2077816867671993749401 : Rat) / 52576119245871815856025)
def q11EdgeS000G038082P08LogP2 : Rat := ((4317322935582255583499513492568013987858801 : Rat) / 2764248314956132758837864366289066603528800625)
def q11EdgeS000G038082P08LogP3 : Rat := ((8970606418739979144157067945752403709195118199901916775766328201 : Rat) / 145333449032333868383679529234620101493556506205384228727625930015625)
def q11EdgeS000G038082P08LogP4 : Rat := ((18639277330104584994687535890128036603279850230365127561354996471289442129836713157601 : Rat) / 7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625)
def q11EdgeS000G038082P08LogP5 : Rat := ((38729004837707511435178908309217054153137153628875092545966784693965271847122043220638770982745445812347001 : Rat) / 401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625)
def q11EdgeS000G038082P08LogP6 : Rat := ((80471779519938914044070650962244603849385540481545620221860484756743561543096648177978011557171674495252789142862202461647896401 : Rat) / 21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625)
theorem q11EdgeS000G038082P08LogH6_exact : hsum (q11EdgeS000G038082P08LogY ^ 2) 6 0 = q11EdgeS000G038082P08LogH6 := by
  have hBridge1 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt2 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge6 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge8 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082P08LogH5_exact : hsum (q11EdgeS000G038082P08LogY ^ 2) 5 1 = q11EdgeS000G038082P08LogH5 := by
  have hBridge1 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt2 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge6 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge8 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2077816867671993749401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 52576119245871815856025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH6)) = q11EdgeS000G038082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 5 0 q11EdgeS000G038082P08LogH6 q11EdgeS000G038082P08LogH5 q11EdgeS000G038082P08LogH6_exact hBridge32
theorem q11EdgeS000G038082P08LogH4_exact : hsum (q11EdgeS000G038082P08LogY ^ 2) 4 2 = q11EdgeS000G038082P08LogH4 := by
  have hBridge1 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt2 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge6 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge8 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P08LogH4 = N3.frac (597037663513637918160884) (5205035805341309769746475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578337311704589974416275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2077816867671993749401 : Int) * (1 : Int) * (578337311704589974416275 : Int) = (2077816867671993749401 : Int) * 52576119245871815856025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH5) = N3.frac (2077816867671993749401) (578337311704589974416275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (578337311704589974416275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5205035805341309769746475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 578337311704589974416275 + (2077816867671993749401 : Int) * 9) * (5205035805341309769746475 : Int) = (597037663513637918160884 : Int) * 9 * 578337311704589974416275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH5)) = N3.frac (597037663513637918160884) (5205035805341309769746475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5205035805341309769746475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5205035805341309769746475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (597037663513637918160884 : Int) * 5205035805341309769746475 = (597037663513637918160884 : Int) * 5205035805341309769746475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH5)) = q11EdgeS000G038082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 4 1 q11EdgeS000G038082P08LogH5 q11EdgeS000G038082P08LogH4 q11EdgeS000G038082P08LogH5_exact hBridge32
theorem q11EdgeS000G038082P08LogH3_exact : hsum (q11EdgeS000G038082P08LogY ^ 2) 3 3 = q11EdgeS000G038082P08LogH3 := by
  have hBridge1 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt2 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge6 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge8 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P08LogH3 = N3.frac (282344327675845933627413720148687784755827675263) (1915624082264600001874640005838323156245458833125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P08LogH4 = N3.frac (597037663513637918160884) (5205035805341309769746475) := rfl
  have hInt19 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5205035805341309769746475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273660583180657143124948572262617593749351261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2077816867671993749401 : Int) * (597037663513637918160884 : Int) * (273660583180657143124948572262617593749351261875 : Int) = (1240534927884112928923592555152884429496630484 : Int) * 52576119245871815856025 * 5205035805341309769746475 := rfl
  have hBridge23 : ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH4) = N3.frac (1240534927884112928923592555152884429496630484) (273660583180657143124948572262617593749351261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273660583180657143124948572262617593749351261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1915624082264600001874640005838323156245458833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273660583180657143124948572262617593749351261875 + (1240534927884112928923592555152884429496630484 : Int) * 7) * (1915624082264600001874640005838323156245458833125 : Int) = (282344327675845933627413720148687784755827675263 : Int) * 7 * 273660583180657143124948572262617593749351261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH4)) = N3.frac (282344327675845933627413720148687784755827675263) (1915624082264600001874640005838323156245458833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1915624082264600001874640005838323156245458833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1915624082264600001874640005838323156245458833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282344327675845933627413720148687784755827675263 : Int) * 1915624082264600001874640005838323156245458833125 = (282344327675845933627413720148687784755827675263 : Int) * 1915624082264600001874640005838323156245458833125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH4)) = q11EdgeS000G038082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 3 2 q11EdgeS000G038082P08LogH4 q11EdgeS000G038082P08LogH3 q11EdgeS000G038082P08LogH4_exact hBridge32
theorem q11EdgeS000G038082P08LogH2_exact : hsum (q11EdgeS000G038082P08LogY ^ 2) 2 4 = q11EdgeS000G038082P08LogH2 := by
  have hBridge1 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt2 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge6 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge8 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P08LogH2 = N3.frac (20729875842417855370739381714313212428450802423961311653454978728933088) (100716080179407370789889913759591730335034658800331270508244769500828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P08LogH3 = N3.frac (282344327675845933627413720148687784755827675263) (1915624082264600001874640005838323156245458833125) := rfl
  have hInt19 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1915624082264600001874640005838323156245458833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100716080179407370789889913759591730335034658800331270508244769500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2077816867671993749401 : Int) * (282344327675845933627413720148687784755827675263 : Int) * (100716080179407370789889913759591730335034658800331270508244769500828125 : Int) = (586659806536381212761398962394866361443870663895057551806024828767463 : Int) * 52576119245871815856025 * 1915624082264600001874640005838323156245458833125 := rfl
  have hBridge23 : ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH3) = N3.frac (586659806536381212761398962394866361443870663895057551806024828767463) (100716080179407370789889913759591730335034658800331270508244769500828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100716080179407370789889913759591730335034658800331270508244769500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100716080179407370789889913759591730335034658800331270508244769500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100716080179407370789889913759591730335034658800331270508244769500828125 + (586659806536381212761398962394866361443870663895057551806024828767463 : Int) * 5) * (100716080179407370789889913759591730335034658800331270508244769500828125 : Int) = (20729875842417855370739381714313212428450802423961311653454978728933088 : Int) * 5 * 100716080179407370789889913759591730335034658800331270508244769500828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH3)) = N3.frac (20729875842417855370739381714313212428450802423961311653454978728933088) (100716080179407370789889913759591730335034658800331270508244769500828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100716080179407370789889913759591730335034658800331270508244769500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100716080179407370789889913759591730335034658800331270508244769500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20729875842417855370739381714313212428450802423961311653454978728933088 : Int) * 100716080179407370789889913759591730335034658800331270508244769500828125 = (20729875842417855370739381714313212428450802423961311653454978728933088 : Int) * 100716080179407370789889913759591730335034658800331270508244769500828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH3)) = q11EdgeS000G038082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 2 3 q11EdgeS000G038082P08LogH3 q11EdgeS000G038082P08LogH2 q11EdgeS000G038082P08LogH3_exact hBridge32
theorem q11EdgeS000G038082P08LogH1_exact : hsum (q11EdgeS000G038082P08LogY ^ 2) 1 5 = q11EdgeS000G038082P08LogH1 := by
  have hBridge1 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt2 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge6 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge8 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P08LogH1 = N3.frac (1808159766186558266189343919918231714192098286847210520427031689007341102690054712626659314663) (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P08LogH2 = N3.frac (20729875842417855370739381714313212428450802423961311653454978728933088) (100716080179407370789889913759591730335034658800331270508244769500828125) := rfl
  have hInt19 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100716080179407370789889913759591730335034658800331270508244769500828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2077816867671993749401 : Int) * (20729875842417855370739381714313212428450802423961311653454978728933088 : Int) * (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 : Int) = (43072885690122000943252413655083870128598982603658945475737234649074477092601743045569080288 : Int) * 52576119245871815856025 * 100716080179407370789889913759591730335034658800331270508244769500828125 := rfl
  have hBridge23 : ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH2) = N3.frac (43072885690122000943252413655083870128598982603658945475737234649074477092601743045569080288) (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 + (43072885690122000943252413655083870128598982603658945475737234649074477092601743045569080288 : Int) * 3) * (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 : Int) = (1808159766186558266189343919918231714192098286847210520427031689007341102690054712626659314663 : Int) * 3 * 5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH2)) = N3.frac (1808159766186558266189343919918231714192098286847210520427031689007341102690054712626659314663) (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1808159766186558266189343919918231714192098286847210520427031689007341102690054712626659314663 : Int) * 5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 = (1808159766186558266189343919918231714192098286847210520427031689007341102690054712626659314663 : Int) * 5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH2)) = q11EdgeS000G038082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 1 4 q11EdgeS000G038082P08LogH2 q11EdgeS000G038082P08LogH1 q11EdgeS000G038082P08LogH2_exact hBridge32
theorem q11EdgeS000G038082P08LogH0_exact : hsum (q11EdgeS000G038082P08LogY ^ 2) 0 6 = q11EdgeS000G038082P08LogH0 := by
  have hBridge1 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt2 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge6 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge8 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P08LogH0 = N3.frac (282161279786541864921360596690475228012997278288891358784587788679552192698291792320074506723421303736418675944344988) (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P08LogH1 = N3.frac (1808159766186558266189343919918231714192098286847210520427031689007341102690054712626659314663) (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125) := rfl
  have hInt19 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2077816867671993749401 : Int) * (1808159766186558266189343919918231714192098286847210520427031689007341102690054712626659314663 : Int) * (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 : Int) = (3757024861628279094962235401414326145900800313490793822589100287002685354320859698458938231401260190790450426766863 : Int) * 52576119245871815856025 * 5295260641489308795738274518789443532190497912730654724853883363074799876792358908743270703125 := rfl
  have hBridge23 : ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH1) = N3.frac (3757024861628279094962235401414326145900800313490793822589100287002685354320859698458938231401260190790450426766863) (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 + (3757024861628279094962235401414326145900800313490793822589100287002685354320859698458938231401260190790450426766863 : Int) * 1) * (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 : Int) = (282161279786541864921360596690475228012997278288891358784587788679552192698291792320074506723421303736418675944344988 : Int) * 1 * 278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH1)) = N3.frac (282161279786541864921360596690475228012997278288891358784587788679552192698291792320074506723421303736418675944344988) (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282161279786541864921360596690475228012997278288891358784587788679552192698291792320074506723421303736418675944344988 : Int) * 278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 = (282161279786541864921360596690475228012997278288891358784587788679552192698291792320074506723421303736418675944344988 : Int) * 278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P08LogY ^ 2) * q11EdgeS000G038082P08LogH1)) = q11EdgeS000G038082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 0 5 q11EdgeS000G038082P08LogH1 q11EdgeS000G038082P08LogH0 q11EdgeS000G038082P08LogH1_exact hBridge32
theorem q11EdgeS000G038082P08LogP0_exact : (q11EdgeS000G038082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P08LogP0 := by
  have hBridge1 : q11EdgeS000G038082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082P08LogP1_exact : (q11EdgeS000G038082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P08LogP1 := by
  have hBridge1 : q11EdgeS000G038082P08LogP1 = N3.frac (2077816867671993749401) (52576119245871815856025) := rfl
  have hBridge2 : q11EdgeS000G038082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt4 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge8 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge10 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2077816867671993749401 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 1 * 52576119245871815856025 := rfl
  have hBridge15 : (q11EdgeS000G038082P08LogP0 * (q11EdgeS000G038082P08LogY ^ 2)) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2077816867671993749401 : Int) * 52576119245871815856025 = (2077816867671993749401 : Int) * 52576119245871815856025 := rfl
  have hBridge19 : (q11EdgeS000G038082P08LogP0 * (q11EdgeS000G038082P08LogY ^ 2)) = q11EdgeS000G038082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 0 q11EdgeS000G038082P08LogP0 q11EdgeS000G038082P08LogP1 q11EdgeS000G038082P08LogP0_exact hBridge19
theorem q11EdgeS000G038082P08LogP2_exact : (q11EdgeS000G038082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P08LogP2 := by
  have hBridge1 : q11EdgeS000G038082P08LogP2 = N3.frac (4317322935582255583499513492568013987858801) (2764248314956132758837864366289066603528800625) := rfl
  have hBridge2 : q11EdgeS000G038082P08LogP1 = N3.frac (2077816867671993749401) (52576119245871815856025) := rfl
  have hBridge3 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt4 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge8 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge10 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge9.trans hBridge8
  have hInt11 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2764248314956132758837864366289066603528800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2077816867671993749401 : Int) * (2077816867671993749401 : Int) * (2764248314956132758837864366289066603528800625 : Int) = (4317322935582255583499513492568013987858801 : Int) * 52576119245871815856025 * 52576119245871815856025 := rfl
  have hBridge15 : (q11EdgeS000G038082P08LogP1 * (q11EdgeS000G038082P08LogY ^ 2)) = N3.frac (4317322935582255583499513492568013987858801) (2764248314956132758837864366289066603528800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2764248314956132758837864366289066603528800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2764248314956132758837864366289066603528800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4317322935582255583499513492568013987858801 : Int) * 2764248314956132758837864366289066603528800625 = (4317322935582255583499513492568013987858801 : Int) * 2764248314956132758837864366289066603528800625 := rfl
  have hBridge19 : (q11EdgeS000G038082P08LogP1 * (q11EdgeS000G038082P08LogY ^ 2)) = q11EdgeS000G038082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 1 q11EdgeS000G038082P08LogP1 q11EdgeS000G038082P08LogP2 q11EdgeS000G038082P08LogP1_exact hBridge19
theorem q11EdgeS000G038082P08LogP3_exact : (q11EdgeS000G038082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P08LogP3 := by
  have hBridge1 : q11EdgeS000G038082P08LogP3 = N3.frac (8970606418739979144157067945752403709195118199901916775766328201) (145333449032333868383679529234620101493556506205384228727625930015625) := rfl
  have hBridge2 : q11EdgeS000G038082P08LogP2 = N3.frac (4317322935582255583499513492568013987858801) (2764248314956132758837864366289066603528800625) := rfl
  have hBridge3 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt4 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge8 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge10 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge9.trans hBridge8
  have hInt11 : (2764248314956132758837864366289066603528800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145333449032333868383679529234620101493556506205384228727625930015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4317322935582255583499513492568013987858801 : Int) * (2077816867671993749401 : Int) * (145333449032333868383679529234620101493556506205384228727625930015625 : Int) = (8970606418739979144157067945752403709195118199901916775766328201 : Int) * 2764248314956132758837864366289066603528800625 * 52576119245871815856025 := rfl
  have hBridge15 : (q11EdgeS000G038082P08LogP2 * (q11EdgeS000G038082P08LogY ^ 2)) = N3.frac (8970606418739979144157067945752403709195118199901916775766328201) (145333449032333868383679529234620101493556506205384228727625930015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145333449032333868383679529234620101493556506205384228727625930015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145333449032333868383679529234620101493556506205384228727625930015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8970606418739979144157067945752403709195118199901916775766328201 : Int) * 145333449032333868383679529234620101493556506205384228727625930015625 = (8970606418739979144157067945752403709195118199901916775766328201 : Int) * 145333449032333868383679529234620101493556506205384228727625930015625 := rfl
  have hBridge19 : (q11EdgeS000G038082P08LogP2 * (q11EdgeS000G038082P08LogY ^ 2)) = q11EdgeS000G038082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 2 q11EdgeS000G038082P08LogP2 q11EdgeS000G038082P08LogP3 q11EdgeS000G038082P08LogP2_exact hBridge19
theorem q11EdgeS000G038082P08LogP4_exact : (q11EdgeS000G038082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P08LogP4 := by
  have hBridge1 : q11EdgeS000G038082P08LogP4 = N3.frac (18639277330104584994687535890128036603279850230365127561354996471289442129836713157601) (7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625) := rfl
  have hBridge2 : q11EdgeS000G038082P08LogP3 = N3.frac (8970606418739979144157067945752403709195118199901916775766328201) (145333449032333868383679529234620101493556506205384228727625930015625) := rfl
  have hBridge3 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt4 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge8 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge10 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge9.trans hBridge8
  have hInt11 : (145333449032333868383679529234620101493556506205384228727625930015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8970606418739979144157067945752403709195118199901916775766328201 : Int) * (2077816867671993749401 : Int) * (7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625 : Int) = (18639277330104584994687535890128036603279850230365127561354996471289442129836713157601 : Int) * 145333449032333868383679529234620101493556506205384228727625930015625 * 52576119245871815856025 := rfl
  have hBridge15 : (q11EdgeS000G038082P08LogP3 * (q11EdgeS000G038082P08LogY ^ 2)) = N3.frac (18639277330104584994687535890128036603279850230365127561354996471289442129836713157601) (7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18639277330104584994687535890128036603279850230365127561354996471289442129836713157601 : Int) * 7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625 = (18639277330104584994687535890128036603279850230365127561354996471289442129836713157601 : Int) * 7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625 := rfl
  have hBridge19 : (q11EdgeS000G038082P08LogP3 * (q11EdgeS000G038082P08LogY ^ 2)) = q11EdgeS000G038082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 3 q11EdgeS000G038082P08LogP3 q11EdgeS000G038082P08LogP4 q11EdgeS000G038082P08LogP3_exact hBridge19
theorem q11EdgeS000G038082P08LogP5_exact : (q11EdgeS000G038082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P08LogP5 := by
  have hBridge1 : q11EdgeS000G038082P08LogP5 = N3.frac (38729004837707511435178908309217054153137153628875092545966784693965271847122043220638770982745445812347001) (401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625) := rfl
  have hBridge2 : q11EdgeS000G038082P08LogP4 = N3.frac (18639277330104584994687535890128036603279850230365127561354996471289442129836713157601) (7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625) := rfl
  have hBridge3 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt4 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge8 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge10 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge9.trans hBridge8
  have hInt11 : (7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18639277330104584994687535890128036603279850230365127561354996471289442129836713157601 : Int) * (2077816867671993749401 : Int) * (401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625 : Int) = (38729004837707511435178908309217054153137153628875092545966784693965271847122043220638770982745445812347001 : Int) * 7641068746737819330069660200273367290318178806249141017105170798087734309945683851000390625 * 52576119245871815856025 := rfl
  have hBridge15 : (q11EdgeS000G038082P08LogP4 * (q11EdgeS000G038082P08LogY ^ 2)) = N3.frac (38729004837707511435178908309217054153137153628875092545966784693965271847122043220638770982745445812347001) (401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38729004837707511435178908309217054153137153628875092545966784693965271847122043220638770982745445812347001 : Int) * 401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625 = (38729004837707511435178908309217054153137153628875092545966784693965271847122043220638770982745445812347001 : Int) * 401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625 := rfl
  have hBridge19 : (q11EdgeS000G038082P08LogP4 * (q11EdgeS000G038082P08LogY ^ 2)) = q11EdgeS000G038082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 4 q11EdgeS000G038082P08LogP4 q11EdgeS000G038082P08LogP5 q11EdgeS000G038082P08LogP4_exact hBridge19
theorem q11EdgeS000G038082P08LogP6_exact : (q11EdgeS000G038082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P08LogP6 := by
  have hBridge1 : q11EdgeS000G038082P08LogP6 = N3.frac (80471779519938914044070650962244603849385540481545620221860484756743561543096648177978011557171674495252789142862202461647896401) (21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625) := rfl
  have hBridge2 : q11EdgeS000G038082P08LogP5 = N3.frac (38729004837707511435178908309217054153137153628875092545966784693965271847122043220638770982745445812347001) (401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625) := rfl
  have hBridge3 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hInt4 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge8 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge10 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge9.trans hBridge8
  have hInt11 : (401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38729004837707511435178908309217054153137153628875092545966784693965271847122043220638770982745445812347001 : Int) * (2077816867671993749401 : Int) * (21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625 : Int) = (80471779519938914044070650962244603849385540481545620221860484756743561543096648177978011557171674495252789142862202461647896401 : Int) * 401737741594391898739391574731689613083833301551804567044731152081601020698370754143745409079394002230343759765625 * 52576119245871815856025 := rfl
  have hBridge15 : (q11EdgeS000G038082P08LogP5 * (q11EdgeS000G038082P08LogY ^ 2)) = N3.frac (80471779519938914044070650962244603849385540481545620221860484756743561543096648177978011557171674495252789142862202461647896401) (21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80471779519938914044070650962244603849385540481545620221860484756743561543096648177978011557171674495252789142862202461647896401 : Int) * 21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625 = (80471779519938914044070650962244603849385540481545620221860484756743561543096648177978011557171674495252789142862202461647896401 : Int) * 21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625 := rfl
  have hBridge19 : (q11EdgeS000G038082P08LogP5 * (q11EdgeS000G038082P08LogY ^ 2)) = q11EdgeS000G038082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08LogY ^ 2) 5 q11EdgeS000G038082P08LogP5 q11EdgeS000G038082P08LogP6 q11EdgeS000G038082P08LogP5_exact hBridge19
def q11EdgeS000G038082P08LogPositive : QI := ⟨((159532610965 : Rat) / 549755813888), ((39883153175 : Rat) / 137438953472)⟩
theorem q11EdgeS000G038082P08LogPositive_exact : logPos q11EdgeS000G038082P08LogArgument q11EdgeS000G038082P08LogK = q11EdgeS000G038082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082P08LogArgument q11EdgeS000G038082P08LogK q11EdgeS000G038082P08LogDown q11EdgeS000G038082P08LogUp q11EdgeS000G038082P08LogY q11EdgeS000G038082P08LogH0 q11EdgeS000G038082P08LogP6 q11EdgeS000G038082P08LogPositive
    q11EdgeS000G038082P08LogDown_exact q11EdgeS000G038082P08LogUp_exact q11EdgeS000G038082P08LogY_exact q11EdgeS000G038082P08LogH0_exact q11EdgeS000G038082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P08LogDown = N3.frac (91855876923) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G038082P08LogUp = N3.frac (734847015385) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082P08LogY = N3.frac (-45583076549) (229294830395) := rfl
  have hBridge7 : q11EdgeS000G038082P08LogH0 = N3.frac (282161279786541864921360596690475228012997278288891358784587788679552192698291792320074506723421303736418675944344988) (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125) := rfl
  have hBridge8 : q11EdgeS000G038082P08LogP6 = N3.frac (80471779519938914044070650962244603849385540481545620221860484756743561543096648177978011557171674495252789142862202461647896401) (21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (91855876923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91855876922 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (229294830395 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229294830394 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-45583076549 : Int) * 1 < (0 : Int) * 229294830395 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45583076548 rfl
  have hBridge16 : q11EdgeS000G038082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G038082P08LogY) = N3.frac (45583076549) (229294830395) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-45583076549) (229294830395))
  have hInt18 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-45583076549 : Int) * (282161279786541864921360596690475228012997278288891358784587788679552192698291792320074506723421303736418675944344988 : Int) * (63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375 : Int) = (-12861779215673744208703597944174248377704684103171190543822488772790663230807033630864366549357128459394552224684302451668486412 : Int) * 229294830395 * 278404254924913585826398361289060901867096477975400564961998688392549507343970932621615568492020043545628225517578125 := rfl
  have hBridge22 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogH0) = N3.frac (-12861779215673744208703597944174248377704684103171190543822488772790663230807033630864366549357128459394552224684302451668486412) (63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12861779215673744208703597944174248377704684103171190543822488772790663230807033630864366549357128459394552224684302451668486412 : Int) * (63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375 : Int) = (-25723558431347488417407195888348496755409368206342381087644977545581326461614067261728733098714256918789104449368604903336972824 : Int) * 1 * 63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogH0)) = N3.frac (-25723558431347488417407195888348496755409368206342381087644977545581326461614067261728733098714256918789104449368604903336972824) (63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4843122164348611079577587907911695798671913202765407479800757389801540749297629828999438936709485863355640431111171809436012377775682631639404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45583076549 : Int) * (80471779519938914044070650962244603849385540481545620221860484756743561543096648177978011557171674495252789142862202461647896401 : Int) * (4843122164348611079577587907911695798671913202765407479800757389801540749297629828999438936709485863355640431111171809436012377775682631639404296875 : Int) = (3668151285891625990674803642376256286128721158384032328408748839864889409781867076402093076849363128451618824604843871768032298331604600149 : Int) * 229294830395 * 21121811407633986224469881633380449761935912583815003631760170760310092028569259401594800341026178953316565160021831156103210312744140625 := rfl
  have hBridge32 : ((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) = N3.frac (3668151285891625990674803642376256286128721158384032328408748839864889409781867076402093076849363128451618824604843871768032298331604600149) (4843122164348611079577587907911695798671913202765407479800757389801540749297629828999438936709485863355640431111171809436012377775682631639404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (229294830395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-45583076549 : Int) * (-45583076549 : Int) * (52576119245871815856025 : Int) = (2077816867671993749401 : Int) * 229294830395 * 229294830395 := rfl
  have hBridge37 : (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) = N3.frac (2077816867671993749401) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G038082P08LogY ^ 2) = (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogY) := pow_two q11EdgeS000G038082P08LogY
  have hBridge39 : (q11EdgeS000G038082P08LogY ^ 2) = N3.frac (2077816867671993749401) (52576119245871815856025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 52576119245871815856025 - (2077816867671993749401 : Int) * 1) * (52576119245871815856025 : Int) = (50498302378199822106624 : Int) * 1 * 52576119245871815856025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2)) = N3.frac (50498302378199822106624) (52576119245871815856025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4843122164348611079577587907911695798671913202765407479800757389801540749297629828999438936709485863355640431111171809436012377775682631639404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (52576119245871815856025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4651721180981627855613717589846261297248728300640290392931477727672778378594116347015820744797178811371465931472498840346097286974223155200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50498302378199822106624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3668151285891625990674803642376256286128721158384032328408748839864889409781867076402093076849363128451618824604843871768032298331604600149 : Int) * 52576119245871815856025 * (4651721180981627855613717589846261297248728300640290392931477727672778378594116347015820744797178811371465931472498840346097286974223155200000000000 : Int) = (3668151285891625990674803642376256286128721158384032328408748839864889409781867076402093076849363128451618824604843871768032298331604600149 : Int) * 4843122164348611079577587907911695798671913202765407479800757389801540749297629828999438936709485863355640431111171809436012377775682631639404296875 * (50498302378199822106624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) / ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2))) = N3.frac (3668151285891625990674803642376256286128721158384032328408748839864889409781867076402093076849363128451618824604843871768032298331604600149) (4651721180981627855613717589846261297248728300640290392931477727672778378594116347015820744797178811371465931472498840346097286974223155200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4651721180981627855613717589846261297248728300640290392931477727672778378594116347015820744797178811371465931472498840346097286974223155200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2325860590490813927806858794923130648624364150320145196465738863836389189297058173507910372398589405685732965736249420173048643487111577600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3668151285891625990674803642376256286128721158384032328408748839864889409781867076402093076849363128451618824604843871768032298331604600149 : Int) * (2325860590490813927806858794923130648624364150320145196465738863836389189297058173507910372398589405685732965736249420173048643487111577600000000000 : Int) = (3668151285891625990674803642376256286128721158384032328408748839864889409781867076402093076849363128451618824604843871768032298331604600149 : Int) * 1 * 4651721180981627855613717589846261297248728300640290392931477727672778378594116347015820744797178811371465931472498840346097286974223155200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) / ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2)))) = N3.frac (3668151285891625990674803642376256286128721158384032328408748839864889409781867076402093076849363128451618824604843871768032298331604600149) (2325860590490813927806858794923130648624364150320145196465738863836389189297058173507910372398589405685732965736249420173048643487111577600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G038082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G038082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G038082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G038082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734847015385 : Int) * 137438953472 - (91855876923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G038082P08LogUp - q11EdgeS000G038082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734847015384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (91855876923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (734847015384 : Int) = (1 : Int) * 1099511627776 * (91855876923 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G038082P08LogUp - q11EdgeS000G038082P08LogDown) / q11EdgeS000G038082P08LogDown) = N3.frac (1) (734847015384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2325860590490813927806858794923130648624364150320145196465738863836389189297058173507910372398589405685732965736249420173048643487111577600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (35818253093558534488225625441816211988815207914930236025572378503080393515174695872021819734938276847560287672338241070664949109701518295040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25723558431347488417407195888348496755409368206342381087644977545581326461614067261728733098714256918789104449368604903336972824 : Int) * 2325860590490813927806858794923130648624364150320145196465738863836389189297058173507910372398589405685732965736249420173048643487111577600000000000 - (3668151285891625990674803642376256286128721158384032328408748839864889409781867076402093076849363128451618824604843871768032298331604600149 : Int) * 63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375) * (35818253093558534488225625441816211988815207914930236025572378503080393515174695872021819734938276847560287672338241070664949109701518295040000000000 : Int) = (-14433289299928162688605469909030181224937020257223934576701884734345082547709199312390575530161577111529153336592443318103208081583178563962696602141 : Int) * 63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375 * 2325860590490813927806858794923130648624364150320145196465738863836389189297058173507910372398589405685732965736249420173048643487111577600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) / ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2))))) = N3.frac (-14433289299928162688605469909030181224937020257223934576701884734345082547709199312390575530161577111529153336592443318103208081583178563962696602141) (35818253093558534488225625441816211988815207914930236025572378503080393515174695872021819734938276847560287672338241070664949109701518295040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G038082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (35818253093558534488225625441816211988815207914930236025572378503080393515174695872021819734938276847560287672338241070664949109701518295040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-14433289299928162688605469909030181224937020257223934576701884734345082547709199312390575530161577111529153336592443318103208081583178563962696602141 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 35818253093558534488225625441816211988815207914930236025572378503080393515174695872021819734938276847560287672338241070664949109701518295040000000000) * (1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000 : Int) = (507521086155003636137202959634352723374929629035529050796817174622347623831075125641582279416375363489841811439527593185417442717039149176321422035637651191 : Int) * 35818253093558534488225625441816211988815207914930236025572378503080393515174695872021819734938276847560287672338241070664949109701518295040000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) / ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2))))) + ((q11EdgeS000G038082P08LogK : Rat) * L2.lo)) = N3.frac (507521086155003636137202959634352723374929629035529050796817174622347623831075125641582279416375363489841811439527593185417442717039149176321422035637651191) (1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2325860590490813927806858794923130648624364150320145196465738863836389189297058173507910372398589405685732965736249420173048643487111577600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (19899029496421408049014236356564562216008448841627908903095765835044663063985942151123233186076820470866826484632356150369416172056399052800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25723558431347488417407195888348496755409368206342381087644977545581326461614067261728733098714256918789104449368604903336972824 : Int) * 2325860590490813927806858794923130648624364150320145196465738863836389189297058173507910372398589405685732965736249420173048643487111577600000000000 + (3668151285891625990674803642376256286128721158384032328408748839864889409781867076402093076849363128451618824604843871768032298331604600149 : Int) * 63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375) * (19899029496421408049014236356564562216008448841627908903095765835044663063985942151123233186076820470866826484632356150369416172056399052800000000000 : Int) = (-8018493992749501712857438553470127244304625913588512721374271677419787933261447495060594209431727969204871655712546400152231572848768764082930509751 : Int) * 63836656414254404122095288165481153062441625748471325525148668875182094468076621921283314488269241795735338413777887263037109375 * 2325860590490813927806858794923130648624364150320145196465738863836389189297058173507910372398589405685732965736249420173048643487111577600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) / ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2))))) = N3.frac (-8018493992749501712857438553470127244304625913588512721374271677419787933261447495060594209431727969204871655712546400152231572848768764082930509751) (19899029496421408049014236356564562216008448841627908903095765835044663063985942151123233186076820470866826484632356150369416172056399052800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19899029496421408049014236356564562216008448841627908903095765835044663063985942151123233186076820470866826484632356150369416172056399052800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734847015384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (179091265467792672441128127209081059944076039574651180127861892515401967575873479360109098674691384237801438361691205353324745548507591475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8018493992749501712857438553470127244304625913588512721374271677419787933261447495060594209431727969204871655712546400152231572848768764082930509751 : Int) * 734847015384 + (1 : Int) * 19899029496421408049014236356564562216008448841627908903095765835044663063985942151123233186076820470866826484632356150369416172056399052800000000000) * (179091265467792672441128127209081059944076039574651180127861892515401967575873479360109098674691384237801438361691205353324745548507591475200000000000 : Int) = (-72166445934501803103196759164405930217704799988067674911480662105556506014146947276180750900730824147663756573274784631806823229769835023946374587759 : Int) * 19899029496421408049014236356564562216008448841627908903095765835044663063985942151123233186076820470866826484632356150369416172056399052800000000000 * 734847015384 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) / ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2))))) + ((q11EdgeS000G038082P08LogUp - q11EdgeS000G038082P08LogDown) / q11EdgeS000G038082P08LogDown)) = N3.frac (-72166445934501803103196759164405930217704799988067674911480662105556506014146947276180750900730824147663756573274784631806823229769835023946374587759) (179091265467792672441128127209081059944076039574651180127861892515401967575873479360109098674691384237801438361691205353324745548507591475200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G038082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (179091265467792672441128127209081059944076039574651180127861892515401967575873479360109098674691384237801438361691205353324745548507591475200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-72166445934501803103196759164405930217704799988067674911480662105556506014146947276180750900730824147663756573274784631806823229769835023946374587759 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 179091265467792672441128127209081059944076039574651180127861892515401967575873479360109098674691384237801438361691205353324745548507591475200000000000) * (1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000 : Int) = (507521091673939283988860006960649291533342025766594275718426916865937056492470742617046427049704805768573444333688953956384421393872635516364714696716826889 : Int) * 179091265467792672441128127209081059944076039574651180127861892515401967575873479360109098674691384237801438361691205353324745548507591475200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) / ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2))))) + ((q11EdgeS000G038082P08LogUp - q11EdgeS000G038082P08LogDown) / q11EdgeS000G038082P08LogDown)) + ((q11EdgeS000G038082P08LogK : Rat) * L2.hi)) = N3.frac (507521091673939283988860006960649291533342025766594275718426916865937056492470742617046427049704805768573444333688953956384421393872635516364714696716826889) (1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319065221930 : Int) * 1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000 ≤ (507521086155003636137202959634352723374929629035529050796817174622347623831075125641582279416375363489841811439527593185417442717039149176321422035637651191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515429746333390211334798099073780968728824990735066198182326994301298794420590994383427113225003396910261633213474597842194692087911738183029343129715081216 rfl
  have hInt115 : (507521086155003636137202959634352723374929629035529050796817174622347623831075125641582279416375363489841811439527593185417442717039149176321422035637651191 : Int) * 1099511627776 < ((319065221930 : Int)+1) * 1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1233508393000522605473093768202401257287542583236136732753824299794423545187548452492638303520029652287018038287416079436367276159232709816970656870284918783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) / ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2))))) + ((q11EdgeS000G038082P08LogK : Rat) * L2.lo))) = N3.frac (319065221930) 1099511627776 := root129_rdn_cert (319065221930 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319065225400 : Int)-1) * 1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000 < (507521091673939283988860006960649291533342025766594275718426916865937056492470742617046427049704805768573444333688953956384421393872635516364714696716826889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1582942157358386189396118783576183875620737644618788473142295182803937350389252598762929495059808119668904904312808165020596069789882990276948495653996068863 rfl
  have hInt119 : (507521091673939283988860006960649291533342025766594275718426916865937056492470742617046427049704805768573444333688953956384421393872635516364714696716826889 : Int) * 1099511627776 ≤ (319065225400 : Int) * 1748938139333912816807891867276182226016367573971202930936151294095722339608139446876065416745033049197279671500890677278561968247144448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165995981975526627411773083699998350395629929352414457793856111291784989218886848113135921685224929528374767188082512257965898457261457723051504346003931136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) / ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2))))) + ((q11EdgeS000G038082P08LogUp - q11EdgeS000G038082P08LogDown) / q11EdgeS000G038082P08LogDown)) + ((q11EdgeS000G038082P08LogK : Rat) * L2.hi))) = N3.frac (319065225400) 1099511627776 := root129_rup_cert (319065225400 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G038082P08LogPositive.lo = N3.frac (159532610965) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G038082P08LogPositive.hi = N3.frac (39883153175) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319065221930 : Int) * 549755813888 = (159532610965 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) / ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2))))) + ((q11EdgeS000G038082P08LogK : Rat) * L2.lo))) = q11EdgeS000G038082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319065225400 : Int) * 137438953472 = (39883153175 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G038082P08LogY * q11EdgeS000G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P08LogY) * q11EdgeS000G038082P08LogP6) / ((1 : Rat) - (q11EdgeS000G038082P08LogY ^ 2))))) + ((q11EdgeS000G038082P08LogUp - q11EdgeS000G038082P08LogDown) / q11EdgeS000G038082P08LogDown)) + ((q11EdgeS000G038082P08LogK : Rat) * L2.hi))) = q11EdgeS000G038082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G038082P08LogValue : QI := ⟨((159532610965 : Rat) / 549755813888), ((39883153175 : Rat) / 137438953472)⟩
theorem q11EdgeS000G038082P08LogValue_exact : logI q11EdgeS000G038082P08LogArgument = q11EdgeS000G038082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082P08LogArgument q11EdgeS000G038082P08LogK q11EdgeS000G038082P08LogPositive q11EdgeS000G038082P08LogValue q11EdgeS000G038082P08LogK_exact q11EdgeS000G038082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P08LogArgument = N3.frac (130762929108861559868863489890080732327681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (130762929108861559868863489890080732327681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130762929108861559868863489890080732327680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P08LogPositive.lo = N3.frac (159532610965) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G038082P08LogPositive.hi = N3.frac (39883153175) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G038082P08LogValue.lo = N3.frac (159532610965) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G038082P08LogValue.hi = N3.frac (39883153175) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159532610965 : Int) * 549755813888 = (159532610965 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G038082P08LogPositive.lo = q11EdgeS000G038082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39883153175 : Int) * 137438953472 = (39883153175 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G038082P08LogPositive.hi = q11EdgeS000G038082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082P08AtanMagnitude : Rat := ((360993236928616056959 : Rat) / 21137928012500000000)
def q11EdgeS000G038082P08AtanReduced : Rat := ((21137928012500000000 : Rat) / 360993236928616056959)
def q11EdgeS000G038082P08AtanRatio : Rat := ((21137928012500000000 : Rat) / 360993236928616056959)
def q11EdgeS000G038082P08AtanDown : Rat := ((32190904509 : Rat) / 549755813888)
def q11EdgeS000G038082P08AtanUp : Rat := ((64381809019 : Rat) / 1099511627776)
def q11EdgeS000G038082P08AtanIndex : Nat := 0
theorem q11EdgeS000G038082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082P08AtanArgument = q11EdgeS000G038082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082P08AtanArgument = N3.frac (360993236928616056959) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (360993236928616056959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360993236928616056959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082P08AtanMagnitude = N3.frac (360993236928616056959) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360993236928616056959 : Int) * 21137928012500000000 = (360993236928616056959 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082P08AtanArgument = q11EdgeS000G038082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082P08AtanMagnitude = q11EdgeS000G038082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G038082P08AtanMagnitude = N3.frac (360993236928616056959) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (360993236928616056959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339855308916116056958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (360993236928616056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360993236928616056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (360993236928616056959 : Int) = (21137928012500000000 : Int) * 1 * (360993236928616056959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082P08AtanMagnitude) = N3.frac (21137928012500000000) (360993236928616056959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082P08AtanReduced = N3.frac (21137928012500000000) (360993236928616056959) := rfl
  have hInt14 : (360993236928616056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (360993236928616056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 360993236928616056959 = (21137928012500000000 : Int) * 360993236928616056959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082P08AtanMagnitude) = q11EdgeS000G038082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082P08AtanIndex_exact : atIdx q11EdgeS000G038082P08AtanReduced = q11EdgeS000G038082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G038082P08AtanReduced = N3.frac (21137928012500000000) (360993236928616056959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (360993236928616056959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360993236928616056958 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21137928012500000000 : Int) * 8 < (1 : Int) * 360993236928616056959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191889812828616056958 rfl
  have hBridge13 : q11EdgeS000G038082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082P08AtanIndex]
theorem q11EdgeS000G038082P08AtanRatio_exact : (q11EdgeS000G038082P08AtanReduced - (q11EdgeS000G038082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082P08AtanReduced * ((q11EdgeS000G038082P08AtanIndex : Rat) / 4)) = q11EdgeS000G038082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G038082P08AtanReduced = N3.frac (21137928012500000000) (360993236928616056959) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (360993236928616056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360993236928616056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 1 - (0 : Int) * 360993236928616056959) * (360993236928616056959 : Int) = (21137928012500000000 : Int) * 360993236928616056959 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082P08AtanReduced - ((q11EdgeS000G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (21137928012500000000) (360993236928616056959) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (360993236928616056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 360993236928616056959 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082P08AtanReduced * ((q11EdgeS000G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082P08AtanReduced * ((q11EdgeS000G038082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (360993236928616056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360993236928616056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21137928012500000000 : Int) * 1 * (360993236928616056959 : Int) = (21137928012500000000 : Int) * 360993236928616056959 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P08AtanReduced - ((q11EdgeS000G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P08AtanReduced * ((q11EdgeS000G038082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21137928012500000000) (360993236928616056959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082P08AtanRatio = N3.frac (21137928012500000000) (360993236928616056959) := rfl
  have hInt35 : (360993236928616056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (360993236928616056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21137928012500000000 : Int) * 360993236928616056959 = (21137928012500000000 : Int) * 360993236928616056959 := rfl
  have hBridge38 : ((q11EdgeS000G038082P08AtanReduced - ((q11EdgeS000G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P08AtanReduced * ((q11EdgeS000G038082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082P08AtanDown_exact : rdn q11EdgeS000G038082P08AtanRatio = q11EdgeS000G038082P08AtanDown := by
  have hBridge1 : q11EdgeS000G038082P08AtanRatio = N3.frac (21137928012500000000) (360993236928616056959) := rfl
  have hInt2 : 0 < (360993236928616056959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64381809018 : Int) * 360993236928616056959 ≤ (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107999597017452143738 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 < ((64381809018 : Int)+1) * 360993236928616056959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252993639911163913220 rfl
  have hBridge5 : (rdn q11EdgeS000G038082P08AtanRatio) = N3.frac (64381809018) 1099511627776 := root129_rdn_cert (64381809018 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64381809018 : Int) * 549755813888 = (32190904509 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082P08AtanRatio) = q11EdgeS000G038082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082P08AtanUp_exact : rup q11EdgeS000G038082P08AtanRatio = q11EdgeS000G038082P08AtanUp := by
  have hBridge1 : q11EdgeS000G038082P08AtanRatio = N3.frac (21137928012500000000) (360993236928616056959) := rfl
  have hInt2 : 0 < (360993236928616056959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64381809019 : Int)-1) * 360993236928616056959 < (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107999597017452143737 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 ≤ (64381809019 : Int) * 360993236928616056959 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252993639911163913221 rfl
  have hBridge5 : (rup q11EdgeS000G038082P08AtanRatio) = N3.frac (64381809019) 1099511627776 := root129_rup_cert (64381809019 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P08AtanUp = N3.frac (64381809019) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64381809019 : Int) * 1099511627776 = (64381809019 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082P08AtanRatio) = q11EdgeS000G038082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082P08AtanH0 : Rat := ((969758114794373482520565940753327915746948692690291944182925566911838562245356506757764389891588132709340939337409690213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G038082P08AtanH1 : Rat := ((3205731979327374642395769381485629359356880548537567084963072036735322763420400005097010121077001 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G038082P08AtanH2 : Rat := ((2120545668644681587631037820856239244381658223314572301408572952084454613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G038082P08AtanH3 : Rat := ((1002110389491252687017220906142282455559037586231 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G038082P08AtanH4 : Rat := ((3315219714942262221662255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G038082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P08AtanP1 : Rat := ((1036254333107556531081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G038082P08AtanP2 : Rat := ((1073823042884186731761839255324178119028561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G038082P08AtanP3 : Rat := ((1112753781179479999456781678477322969262136945594888538723204441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G038082P08AtanP4 : Rat := ((1153095927429053936774858673958129970855692759409206750929313924781005863514333730721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G038082P08AtanP5 : Rat := ((1194900651287033690031552906524896938741335391157494958186536332375437180949849289345214143890299921039401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G038082P08AtanP6 : Rat := ((1238220977529230057051036587839341265210485330585258228864928495722265951957460837494744375610933057052574999686219179482122481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G038082P08AtanH6_exact : hsum (-q11EdgeS000G038082P08AtanDown ^ 2) 6 0 = q11EdgeS000G038082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge8 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (-1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082P08AtanH5_exact : hsum (-q11EdgeS000G038082P08AtanDown ^ 2) 5 1 = q11EdgeS000G038082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge8 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (-1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1036254333107556531081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH6)) = q11EdgeS000G038082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P08AtanDown ^ 2) 5 0 q11EdgeS000G038082P08AtanH6 q11EdgeS000G038082P08AtanH5 q11EdgeS000G038082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7298f8d1cd2293ce : q11EdgeS000G038082P08AtanH4 = N3.frac (3315219714942262221662255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanH4_exact : hsum (-q11EdgeS000G038082P08AtanDown ^ 2) 4 2 = q11EdgeS000G038082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge8 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (-1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P08AtanH4 = N3.frac (3315219714942262221662255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7298f8d1cd2293ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1036254333107556531081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1036254333107556531081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH5) = N3.frac (-1036254333107556531081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1036254333107556531081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315219714942262221662255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH5)) = N3.frac (3315219714942262221662255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315219714942262221662255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315219714942262221662255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH5)) = q11EdgeS000G038082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P08AtanDown ^ 2) 4 1 q11EdgeS000G038082P08AtanH5 q11EdgeS000G038082P08AtanH4 q11EdgeS000G038082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_32cdc311eddfda65 : q11EdgeS000G038082P08AtanH3 = N3.frac (1002110389491252687017220906142282455559037586231) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanH3_exact : hsum (-q11EdgeS000G038082P08AtanDown ^ 2) 3 3 = q11EdgeS000G038082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge8 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (-1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P08AtanH3 = N3.frac (1002110389491252687017220906142282455559037586231) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32cdc311eddfda65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P08AtanH4 = N3.frac (3315219714942262221662255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7298f8d1cd2293ce
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1036254333107556531081 : Int) * (3315219714942262221662255 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-381712310534724178258916621451731493488005295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH4) = N3.frac (-381712310534724178258916621451731493488005295) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-381712310534724178258916621451731493488005295 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002110389491252687017220906142282455559037586231 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH4)) = N3.frac (1002110389491252687017220906142282455559037586231) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002110389491252687017220906142282455559037586231 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002110389491252687017220906142282455559037586231 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH4)) = q11EdgeS000G038082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P08AtanDown ^ 2) 3 2 q11EdgeS000G038082P08AtanH4 q11EdgeS000G038082P08AtanH3 q11EdgeS000G038082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_30e13a4973639b26 : q11EdgeS000G038082P08AtanH2 = N3.frac (2120545668644681587631037820856239244381658223314572301408572952084454613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanH2_exact : hsum (-q11EdgeS000G038082P08AtanDown ^ 2) 2 4 = q11EdgeS000G038082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge8 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (-1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P08AtanH2 = N3.frac (2120545668644681587631037820856239244381658223314572301408572952084454613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_30e13a4973639b26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P08AtanH3 = N3.frac (1002110389491252687017220906142282455559037586231) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_32cdc311eddfda65
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1036254333107556531081 : Int) * (1002110389491252687017220906142282455559037586231 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1038441233362411779773396945016918994656668022781351516296901769145711 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH3) = N3.frac (-1038441233362411779773396945016918994656668022781351516296901769145711) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1038441233362411779773396945016918994656668022781351516296901769145711 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120545668644681587631037820856239244381658223314572301408572952084454613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH3)) = N3.frac (2120545668644681587631037820856239244381658223314572301408572952084454613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120545668644681587631037820856239244381658223314572301408572952084454613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120545668644681587631037820856239244381658223314572301408572952084454613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH3)) = q11EdgeS000G038082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P08AtanDown ^ 2) 2 3 q11EdgeS000G038082P08AtanH3 q11EdgeS000G038082P08AtanH2 q11EdgeS000G038082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8500c504de53ce10 : q11EdgeS000G038082P08AtanH1 = N3.frac (3205731979327374642395769381485629359356880548537567084963072036735322763420400005097010121077001) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanH1_exact : hsum (-q11EdgeS000G038082P08AtanDown ^ 2) 1 5 = q11EdgeS000G038082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge8 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (-1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P08AtanH1 = N3.frac (3205731979327374642395769381485629359356880548537567084963072036735322763420400005097010121077001) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8500c504de53ce10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P08AtanH2 = N3.frac (2120545668644681587631037820856239244381658223314572301408572952084454613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_30e13a4973639b26
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1036254333107556531081 : Int) * (2120545668644681587631037820856239244381658223314572301408572952084454613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2197424637685512068706243769474541831614349845955914946698668759520790351463815695320068326653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH2) = N3.frac (-2197424637685512068706243769474541831614349845955914946698668759520790351463815695320068326653) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2197424637685512068706243769474541831614349845955914946698668759520790351463815695320068326653 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3205731979327374642395769381485629359356880548537567084963072036735322763420400005097010121077001 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH2)) = N3.frac (3205731979327374642395769381485629359356880548537567084963072036735322763420400005097010121077001) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3205731979327374642395769381485629359356880548537567084963072036735322763420400005097010121077001 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3205731979327374642395769381485629359356880548537567084963072036735322763420400005097010121077001 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH2)) = q11EdgeS000G038082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P08AtanDown ^ 2) 1 4 q11EdgeS000G038082P08AtanH2 q11EdgeS000G038082P08AtanH1 q11EdgeS000G038082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a3e11448a2c92b21 : q11EdgeS000G038082P08AtanH0 = N3.frac (969758114794373482520565940753327915746948692690291944182925566911838562245356506757764389891588132709340939337409690213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanH0_exact : hsum (-q11EdgeS000G038082P08AtanDown ^ 2) 0 6 = q11EdgeS000G038082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge8 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (-1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P08AtanH0 = N3.frac (969758114794373482520565940753327915746948692690291944182925566911838562245356506757764389891588132709340939337409690213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a3e11448a2c92b21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P08AtanH1 = N3.frac (3205731979327374642395769381485629359356880548537567084963072036735322763420400005097010121077001) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8500c504de53ce10
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1036254333107556531081 : Int) * (3205731979327374642395769381485629359356880548537567084963072036735322763420400005097010121077001 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1107317884786485269989607314210728410216082933976661715320382568776022204334762707483130628776188680134374343750256027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH1) = N3.frac (-1107317884786485269989607314210728410216082933976661715320382568776022204334762707483130628776188680134374343750256027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1107317884786485269989607314210728410216082933976661715320382568776022204334762707483130628776188680134374343750256027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969758114794373482520565940753327915746948692690291944182925566911838562245356506757764389891588132709340939337409690213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH1)) = N3.frac (969758114794373482520565940753327915746948692690291944182925566911838562245356506757764389891588132709340939337409690213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969758114794373482520565940753327915746948692690291944182925566911838562245356506757764389891588132709340939337409690213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969758114794373482520565940753327915746948692690291944182925566911838562245356506757764389891588132709340939337409690213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P08AtanDown ^ 2)) * q11EdgeS000G038082P08AtanH1)) = q11EdgeS000G038082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P08AtanDown ^ 2) 0 5 q11EdgeS000G038082P08AtanH1 q11EdgeS000G038082P08AtanH0 q11EdgeS000G038082P08AtanH1_exact hBridge33
theorem q11EdgeS000G038082P08AtanP0_exact : (q11EdgeS000G038082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G038082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dca94de1e6f784fc : q11EdgeS000G038082P08AtanP1 = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanP1_exact : (q11EdgeS000G038082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G038082P08AtanP1 = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dca94de1e6f784fc
  have hBridge2 : q11EdgeS000G038082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge10 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1036254333107556531081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P08AtanP0 * (q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1036254333107556531081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1036254333107556531081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P08AtanP0 * (q11EdgeS000G038082P08AtanDown ^ 2)) = q11EdgeS000G038082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08AtanDown ^ 2) 0 q11EdgeS000G038082P08AtanP0 q11EdgeS000G038082P08AtanP1 q11EdgeS000G038082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_71b5e95a3468750f : q11EdgeS000G038082P08AtanP2 = N3.frac (1073823042884186731761839255324178119028561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanP2_exact : (q11EdgeS000G038082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G038082P08AtanP2 = N3.frac (1073823042884186731761839255324178119028561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_71b5e95a3468750f
  have hBridge2 : q11EdgeS000G038082P08AtanP1 = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dca94de1e6f784fc
  have hBridge3 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge10 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1036254333107556531081 : Int) * (1036254333107556531081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1073823042884186731761839255324178119028561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P08AtanP1 * (q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (1073823042884186731761839255324178119028561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1073823042884186731761839255324178119028561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1073823042884186731761839255324178119028561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P08AtanP1 * (q11EdgeS000G038082P08AtanDown ^ 2)) = q11EdgeS000G038082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08AtanDown ^ 2) 1 q11EdgeS000G038082P08AtanP1 q11EdgeS000G038082P08AtanP2 q11EdgeS000G038082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5567bae682120199 : q11EdgeS000G038082P08AtanP3 = N3.frac (1112753781179479999456781678477322969262136945594888538723204441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanP3_exact : (q11EdgeS000G038082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G038082P08AtanP3 = N3.frac (1112753781179479999456781678477322969262136945594888538723204441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5567bae682120199
  have hBridge2 : q11EdgeS000G038082P08AtanP2 = N3.frac (1073823042884186731761839255324178119028561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_71b5e95a3468750f
  have hBridge3 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge10 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1073823042884186731761839255324178119028561 : Int) * (1036254333107556531081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1112753781179479999456781678477322969262136945594888538723204441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P08AtanP2 * (q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (1112753781179479999456781678477322969262136945594888538723204441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1112753781179479999456781678477322969262136945594888538723204441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1112753781179479999456781678477322969262136945594888538723204441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P08AtanP2 * (q11EdgeS000G038082P08AtanDown ^ 2)) = q11EdgeS000G038082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08AtanDown ^ 2) 2 q11EdgeS000G038082P08AtanP2 q11EdgeS000G038082P08AtanP3 q11EdgeS000G038082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7b49f87421a2a1d6 : q11EdgeS000G038082P08AtanP4 = N3.frac (1153095927429053936774858673958129970855692759409206750929313924781005863514333730721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanP4_exact : (q11EdgeS000G038082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G038082P08AtanP4 = N3.frac (1153095927429053936774858673958129970855692759409206750929313924781005863514333730721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b49f87421a2a1d6
  have hBridge2 : q11EdgeS000G038082P08AtanP3 = N3.frac (1112753781179479999456781678477322969262136945594888538723204441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5567bae682120199
  have hBridge3 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge10 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1112753781179479999456781678477322969262136945594888538723204441 : Int) * (1036254333107556531081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1153095927429053936774858673958129970855692759409206750929313924781005863514333730721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P08AtanP3 * (q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (1153095927429053936774858673958129970855692759409206750929313924781005863514333730721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1153095927429053936774858673958129970855692759409206750929313924781005863514333730721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1153095927429053936774858673958129970855692759409206750929313924781005863514333730721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P08AtanP3 * (q11EdgeS000G038082P08AtanDown ^ 2)) = q11EdgeS000G038082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08AtanDown ^ 2) 3 q11EdgeS000G038082P08AtanP3 q11EdgeS000G038082P08AtanP4 q11EdgeS000G038082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_41435c7b572e83c6 : q11EdgeS000G038082P08AtanP5 = N3.frac (1194900651287033690031552906524896938741335391157494958186536332375437180949849289345214143890299921039401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanP5_exact : (q11EdgeS000G038082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G038082P08AtanP5 = N3.frac (1194900651287033690031552906524896938741335391157494958186536332375437180949849289345214143890299921039401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_41435c7b572e83c6
  have hBridge2 : q11EdgeS000G038082P08AtanP4 = N3.frac (1153095927429053936774858673958129970855692759409206750929313924781005863514333730721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b49f87421a2a1d6
  have hBridge3 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge10 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1153095927429053936774858673958129970855692759409206750929313924781005863514333730721 : Int) * (1036254333107556531081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1194900651287033690031552906524896938741335391157494958186536332375437180949849289345214143890299921039401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P08AtanP4 * (q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (1194900651287033690031552906524896938741335391157494958186536332375437180949849289345214143890299921039401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1194900651287033690031552906524896938741335391157494958186536332375437180949849289345214143890299921039401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1194900651287033690031552906524896938741335391157494958186536332375437180949849289345214143890299921039401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P08AtanP4 * (q11EdgeS000G038082P08AtanDown ^ 2)) = q11EdgeS000G038082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08AtanDown ^ 2) 4 q11EdgeS000G038082P08AtanP4 q11EdgeS000G038082P08AtanP5 q11EdgeS000G038082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b0076c68420d962 : q11EdgeS000G038082P08AtanP6 = N3.frac (1238220977529230057051036587839341265210485330585258228864928495722265951957460837494744375610933057052574999686219179482122481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanP6_exact : (q11EdgeS000G038082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G038082P08AtanP6 = N3.frac (1238220977529230057051036587839341265210485330585258228864928495722265951957460837494744375610933057052574999686219179482122481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b0076c68420d962
  have hBridge2 : q11EdgeS000G038082P08AtanP5 = N3.frac (1194900651287033690031552906524896938741335391157494958186536332375437180949849289345214143890299921039401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_41435c7b572e83c6
  have hBridge3 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32190904509 : Int) * (32190904509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1036254333107556531081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P08AtanDown ^ 2) = (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanDown) := pow_two q11EdgeS000G038082P08AtanDown
  have hBridge10 : (q11EdgeS000G038082P08AtanDown ^ 2) = N3.frac (1036254333107556531081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1194900651287033690031552906524896938741335391157494958186536332375437180949849289345214143890299921039401 : Int) * (1036254333107556531081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1238220977529230057051036587839341265210485330585258228864928495722265951957460837494744375610933057052574999686219179482122481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P08AtanP5 * (q11EdgeS000G038082P08AtanDown ^ 2)) = N3.frac (1238220977529230057051036587839341265210485330585258228864928495722265951957460837494744375610933057052574999686219179482122481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1238220977529230057051036587839341265210485330585258228864928495722265951957460837494744375610933057052574999686219179482122481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1238220977529230057051036587839341265210485330585258228864928495722265951957460837494744375610933057052574999686219179482122481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P08AtanP5 * (q11EdgeS000G038082P08AtanDown ^ 2)) = q11EdgeS000G038082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P08AtanDown ^ 2) 5 q11EdgeS000G038082P08AtanP5 q11EdgeS000G038082P08AtanP6 q11EdgeS000G038082P08AtanP5_exact hBridge19
def q11EdgeS000G038082P08AtanSeries : QI := ⟨((122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859 : Rat) / (5005 * 2 ^ 507)), ((122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G038082P08AtanShifted : QI := ⟨((122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859 : Rat) / (5005 * 2 ^ 507)), ((122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G038082P08AtanPositive : QI := ⟨((60489817194359234800184422289919389925867463274999259865298829970485704033943904673758728043466312910503438369232513649465038258503149395695930696379041076326710801139719 : Rat) / (95462799072265625 * 2 ^ 507)), ((60489817194395613663934636284610150256711115094173419747846426121469530481508293445584541373723050513420633887627206425262230105551424891502920646382373272772717994506233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G038082P08AtanValue : QI := ⟨((831400223827 : Rat) / 549755813888), ((207850055957 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_4d8ab1d04d97ee00 : q11EdgeS000G038082P08AtanSeries.lo = N3.frac (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_286b0dbc58d5cee7 : q11EdgeS000G038082P08AtanSeries.hi = N3.frac (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanSeries_exact : atser q11EdgeS000G038082P08AtanRatio = q11EdgeS000G038082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082P08AtanRatio q11EdgeS000G038082P08AtanDown q11EdgeS000G038082P08AtanUp q11EdgeS000G038082P08AtanH0 q11EdgeS000G038082P08AtanP6 q11EdgeS000G038082P08AtanSeries
    q11EdgeS000G038082P08AtanDown_exact q11EdgeS000G038082P08AtanUp_exact q11EdgeS000G038082P08AtanH0_exact q11EdgeS000G038082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P08AtanDown = N3.frac (32190904509) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G038082P08AtanUp = N3.frac (64381809019) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082P08AtanH0 = N3.frac (969758114794373482520565940753327915746948692690291944182925566911838562245356506757764389891588132709340939337409690213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a3e11448a2c92b21
  have hBridge7 : q11EdgeS000G038082P08AtanP6 = N3.frac (1238220977529230057051036587839341265210485330585258228864928495722265951957460837494744375610933057052574999686219179482122481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b0076c68420d962
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (32190904509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32190904509 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (32190904509 : Int) * (969758114794373482520565940753327915746948692690291944182925566911838562245356506757764389891588132709340939337409690213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (31217390870173536946301318827428130459774022774515574286524514952713685178864123937701006669320758442404013630534917069057954870417 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanH0) = N3.frac (31217390870173536946301318827428130459774022774515574286524514952713685178864123937701006669320758442404013630534917069057954870417) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32190904509 : Int) * (1238220977529230057051036587839341265210485330585258228864928495722265951957460837494744375610933057052574999686219179482122481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (39859453248684079522822540938601425301853977062415344728497380664908478244564603449900482984656374575970890807459786569953336858513166829 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanP6) = N3.frac (39859453248684079522822540938601425301853977062415344728497380664908478244564603449900482984656374575970890807459786569953336858513166829) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (39859453248684079522822540938601425301853977062415344728497380664908478244564603449900482984656374575970890807459786569953336858513166829 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (39859453248684079522822540938601425301853977062415344728497380664908478244564603449900482984656374575970890807459786569953336858513166829 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanP6) / (13 : Rat)) = N3.frac (39859453248684079522822540938601425301853977062415344728497380664908478244564603449900482984656374575970890807459786569953336858513166829) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((31217390870173536946301318827428130459774022774515574286524514952713685178864123937701006669320758442404013630534917069057954870417 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (39859453248684079522822540938601425301853977062415344728497380664908478244564603449900482984656374575970890807459786569953336858513166829 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanH0) - ((q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanP6) / (13 : Rat))) = N3.frac (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((31217390870173536946301318827428130459774022774515574286524514952713685178864123937701006669320758442404013630534917069057954870417 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (39859453248684079522822540938601425301853977062415344728497380664908478244564603449900482984656374575970890807459786569953336858513166829 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (122653406992853066634723605628686622306735283336450258100092133151171083851800432749841604989609906966540296452767697336660276189193745278685871800990414189 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanH0) + ((q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanP6) / (13 : Rat))) = N3.frac (122653406992853066634723605628686622306735283336450258100092133151171083851800432749841604989609906966540296452767697336660276189193745278685871800990414189) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64381809019 : Int) * 549755813888 - (32190904509 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G038082P08AtanUp - q11EdgeS000G038082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((122653406992853066634723605628686622306735283336450258100092133151171083851800432749841604989609906966540296452767697336660276189193745278685871800990414189 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanH0) + ((q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P08AtanUp - q11EdgeS000G038082P08AtanDown)) = N3.frac (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082P08AtanSeries.lo = N3.frac (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d8ab1d04d97ee00
  have hBridge52 : q11EdgeS000G038082P08AtanSeries.hi = N3.frac (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_286b0dbc58d5cee7
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanH0) - ((q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanP6) / (13 : Rat))) = q11EdgeS000G038082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanH0) + ((q11EdgeS000G038082P08AtanDown * q11EdgeS000G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P08AtanUp - q11EdgeS000G038082P08AtanDown)) = q11EdgeS000G038082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_154ad6eb9419b141 : q11EdgeS000G038082P08AtanShifted.lo = N3.frac (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddf3f822e5359ab3 : q11EdgeS000G038082P08AtanShifted.hi = N3.frac (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanShifted_exact : atanS q11EdgeS000G038082P08AtanReduced = q11EdgeS000G038082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082P08AtanReduced q11EdgeS000G038082P08AtanRatio q11EdgeS000G038082P08AtanIndex q11EdgeS000G038082P08AtanSeries q11EdgeS000G038082P08AtanShifted
    q11EdgeS000G038082P08AtanIndex_exact q11EdgeS000G038082P08AtanRatio_exact q11EdgeS000G038082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P08AtanSeries.lo = N3.frac (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d8ab1d04d97ee00
  have hBridge5 : q11EdgeS000G038082P08AtanSeries.hi = N3.frac (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_286b0dbc58d5cee7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082P08AtanSeries.lo) = N3.frac (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082P08AtanSeries.hi) = N3.frac (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082P08AtanShifted.lo = N3.frac (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_154ad6eb9419b141
  have hBridge17 : q11EdgeS000G038082P08AtanShifted.hi = N3.frac (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddf3f822e5359ab3
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082P08AtanSeries.lo) = q11EdgeS000G038082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082P08AtanSeries.hi) = q11EdgeS000G038082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c3b787d9a07a8ddb : q11EdgeS000G038082P08AtanPositive.lo = N3.frac (60489817194359234800184422289919389925867463274999259865298829970485704033943904673758728043466312910503438369232513649465038258503149395695930696379041076326710801139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_179a96a83c9459ac : q11EdgeS000G038082P08AtanPositive.hi = N3.frac (60489817194395613663934636284610150256711115094173419747846426121469530481508293445584541373723050513420633887627206425262230105551424891502920646382373272772717994506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P08AtanPositive_exact : atanP q11EdgeS000G038082P08AtanMagnitude = q11EdgeS000G038082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082P08AtanMagnitude q11EdgeS000G038082P08AtanReduced q11EdgeS000G038082P08AtanShifted q11EdgeS000G038082P08AtanPositive
    q11EdgeS000G038082P08AtanReduced_exact q11EdgeS000G038082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P08AtanMagnitude = N3.frac (360993236928616056959) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (360993236928616056959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339855308916116056958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082P08AtanShifted.lo = N3.frac (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_154ad6eb9419b141
  have hBridge24 : q11EdgeS000G038082P08AtanShifted.hi = N3.frac (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddf3f822e5359ab3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (122653406994760336104246498831575403329088163873592803718260856370171337829208267900329022827586241444791367902432606246604446129085312309725280720418878829 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60489817194359234800184422289919389925867463274999259865298829970485704033943904673758728043466312910503438369232513649465038258503149395695930696379041076326710801139719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P08AtanShifted.hi) = N3.frac (60489817194359234800184422289919389925867463274999259865298829970485704033943904673758728043466312910503438369232513649465038258503149395695930696379041076326710801139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (122653406992853035942944604141945389733378760613352775672529795091355642908817320770313356674865250543168398267359273839074354445158086414616490745851955859 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60489817194395613663934636284610150256711115094173419747846426121469530481508293445584541373723050513420633887627206425262230105551424891502920646382373272772717994506233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P08AtanShifted.lo) = N3.frac (60489817194395613663934636284610150256711115094173419747846426121469530481508293445584541373723050513420633887627206425262230105551424891502920646382373272772717994506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082P08AtanPositive.lo = N3.frac (60489817194359234800184422289919389925867463274999259865298829970485704033943904673758728043466312910503438369232513649465038258503149395695930696379041076326710801139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3b787d9a07a8ddb
  have hBridge46 : q11EdgeS000G038082P08AtanPositive.hi = N3.frac (60489817194395613663934636284610150256711115094173419747846426121469530481508293445584541373723050513420633887627206425262230105551424891502920646382373272772717994506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_179a96a83c9459ac
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60489817194359234800184422289919389925867463274999259865298829970485704033943904673758728043466312910503438369232513649465038258503149395695930696379041076326710801139719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60489817194359234800184422289919389925867463274999259865298829970485704033943904673758728043466312910503438369232513649465038258503149395695930696379041076326710801139719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P08AtanShifted.hi) = q11EdgeS000G038082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60489817194395613663934636284610150256711115094173419747846426121469530481508293445584541373723050513420633887627206425262230105551424891502920646382373272772717994506233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60489817194395613663934636284610150256711115094173419747846426121469530481508293445584541373723050513420633887627206425262230105551424891502920646382373272772717994506233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P08AtanShifted.lo) = q11EdgeS000G038082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082P08AtanValue_exact : atanI q11EdgeS000G038082P08AtanArgument = q11EdgeS000G038082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082P08AtanArgument q11EdgeS000G038082P08AtanMagnitude q11EdgeS000G038082P08AtanPositive q11EdgeS000G038082P08AtanValue
    q11EdgeS000G038082P08AtanMagnitude_exact q11EdgeS000G038082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P08AtanArgument = N3.frac (360993236928616056959) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (360993236928616056959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360993236928616056959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P08AtanPositive.lo = N3.frac (60489817194359234800184422289919389925867463274999259865298829970485704033943904673758728043466312910503438369232513649465038258503149395695930696379041076326710801139719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3b787d9a07a8ddb
  have hBridge10 : q11EdgeS000G038082P08AtanPositive.hi = N3.frac (60489817194395613663934636284610150256711115094173419747846426121469530481508293445584541373723050513420633887627206425262230105551424891502920646382373272772717994506233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_179a96a83c9459ac
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1662800447654 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60489817194359234800184422289919389925867463274999259865298829970485704033943904673758728043466312910503438369232513649465038258503149395695930696379041076326710801139719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3093759046925353714475032186689539847478498988562417622106010231994624570143045349445317463971585275066600410047660226679771409445343931295632667817651749133473697234944 rfl
  have hInt13 : (60489817194359234800184422289919389925867463274999259865298829970485704033943904673758728043466312910503438369232513649465038258503149395695930696379041076326710801139719 : Int) * 1099511627776 < ((1662800447654 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36904580778563391547771096799204341394817139293775324739622196060293338445006847588032140573360324653010030093024698551155024413338241010676802099235148250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G038082P08AtanPositive.lo) = N3.frac (1662800447654) 1099511627776 := root129_rdn_cert (1662800447654 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1662800447656 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60489817194395613663934636284610150256711115094173419747846426121469530481508293445584541373723050513420633887627206425262230105551424891502920646382373272772717994506233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3094402920075717623002216313787569661547001203409093024477085150307270635690614697672893201433645917990774263173525246650386835098741636359837839183623023354471207927807 rfl
  have hInt17 : (60489817194395613663934636284610150256711115094173419747846426121469530481508293445584541373723050513420633887627206425262230105551424891502920646382373272772717994506233 : Int) * 1099511627776 ≤ (1662800447656 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36903936905413027639243912672106311580748637078928649337251121141980692379459278239804564835898264010085856239898833531184408987684843305612596927869176976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G038082P08AtanPositive.hi) = N3.frac (1662800447656) 1099511627776 := root129_rup_cert (1662800447656 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082P08AtanValue.lo = N3.frac (831400223827) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G038082P08AtanValue.hi = N3.frac (207850055957) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662800447654 : Int) * 549755813888 = (831400223827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082P08AtanPositive.lo) = q11EdgeS000G038082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662800447656 : Int) * 137438953472 = (207850055957 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082P08AtanPositive.hi) = q11EdgeS000G038082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082P08 : EV := ⟨⟨((-972520815919 : Rat) / 1099511627776), ((-972520813915 : Rat) / 1099511627776)⟩, ⟨((159532610965 : Rat) / 1099511627776), ((39883153175 : Rat) / 274877906944)⟩, ⟨((831400223827 : Rat) / 549755813888), ((207850055957 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G038082P08AtU_exact : edge q11EdgeS000G038082P08U q11EdgeS000G038082Y = q11EdgeS000G038082P08 := by
  refine q11Edge082_exact q11EdgeS000G038082P08U q11EdgeS000G038082Y q11EdgeS000G038082P08LogArgument q11EdgeS000G038082P08AtanArgument q11EdgeS000G038082P08LogValue q11EdgeS000G038082P08AtanValue q11EdgeS000G038082P08
    q11EdgeS000G038082P08LogArgument_exact q11EdgeS000G038082P08AtanArgument_exact q11EdgeS000G038082P08LogValue_exact q11EdgeS000G038082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P08U = N3.frac (360993236928616056959) (312772648958280205000) := rfl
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
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (360993236928616056959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360993236928616056959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082P08LogValue.lo = N3.frac (159532610965) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G038082P08LogValue.hi = N3.frac (39883153175) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159532610965 : Int) * (1099511627776 : Int) = (159532610965 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.lo) = N3.frac (159532610965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39883153175 : Int) * (274877906944 : Int) = (39883153175 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.hi) = N3.frac (39883153175) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082P08AtanValue.lo = N3.frac (831400223827) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G038082P08AtanValue.hi = N3.frac (207850055957) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159532610965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939979016811 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.lo) - (1 : Rat)) = N3.frac (-939979016811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (360993236928616056959 : Int) * (-939979016811 : Int) * (343897164379930098913068974080000 : Int) = (-339326067923580898611228394537749 : Int) * 312772648958280205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.lo) - (1 : Rat))) = N3.frac (-339326067923580898611228394537749) (343897164379930098913068974080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (831400223827 : Int) * (1074678638687281559103340544 : Int) = (109837988005196957836484375 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082P08AtanValue.lo) = N3.frac (109837988005196957836484375) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-339326067923580898611228394537749 : Int) * 1074678638687281559103340544 + (109837988005196957836484375 : Int) * 343897164379930098913068974080000) * (343897164379930098913068974080000 : Int) = (-304177911761917872103553394537749 : Int) * 343897164379930098913068974080000 * 1074678638687281559103340544 := rfl
  have hBridge57 : ((q11EdgeS000G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P08AtanValue.lo)) = N3.frac (-304177911761917872103553394537749) (343897164379930098913068974080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39883153175 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-234994753769 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.hi) - (1 : Rat)) = N3.frac (-234994753769) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85974291094982524728267243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (360993236928616056959 : Int) * (-234994753769 : Int) * (85974291094982524728267243520000 : Int) = (-84831516824314408135019883928471 : Int) * 312772648958280205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.hi) - (1 : Rat))) = N3.frac (-84831516824314408135019883928471) (85974291094982524728267243520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268669659671820389775835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (207850055957 : Int) * (268669659671820389775835136 : Int) = (27459497001332267471640625 : Int) * 62554529791656041 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082P08AtanValue.hi) = N3.frac (27459497001332267471640625) (268669659671820389775835136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85974291094982524728267243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268669659671820389775835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85974291094982524728267243520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-84831516824314408135019883928471 : Int) * 268669659671820389775835136 + (27459497001332267471640625 : Int) * 85974291094982524728267243520000) * (85974291094982524728267243520000 : Int) = (-76044477783888082544094883928471 : Int) * 85974291094982524728267243520000 * 268669659671820389775835136 := rfl
  have hBridge77 : ((q11EdgeS000G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P08AtanValue.hi)) = N3.frac (-76044477783888082544094883928471) (85974291094982524728267243520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343897164379930098913068974080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-972520815919 : Int) * 343897164379930098913068974080000 ≤ (-304177911761917872103553394537749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149267778920039662675112310603776 rfl
  have hInt80 : (-304177911761917872103553394537749 : Int) * 1099511627776 < ((-972520815919 : Int)+1) * 343897164379930098913068974080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194629385459890436237956663476223 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P08AtanValue.lo))) = N3.frac (-972520815919) 1099511627776 := root129_rdn_cert (-972520815919 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85974291094982524728267243520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-972520813915 : Int)-1) * 85974291094982524728267243520000 < (-76044477783888082544094883928471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4861028265839275645246063509503 rfl
  have hInt84 : (-76044477783888082544094883928471 : Int) * 1099511627776 ≤ (-972520813915 : Int) * 85974291094982524728267243520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81113262829143249083021180010496 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P08AtanValue.hi))) = N3.frac (-972520813915) 1099511627776 := root129_rup_cert (-972520813915 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082P08.g.lo = N3.frac (-972520815919) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-972520815919 : Int) * 1099511627776 = (-972520815919 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P08AtanValue.lo))) = q11EdgeS000G038082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082P08.g.hi = N3.frac (-972520813915) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-972520813915 : Int) * 1099511627776 = (-972520813915 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P08AtanValue.hi))) = q11EdgeS000G038082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082P08.l.lo = N3.frac (159532610965) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159532610965 : Int) * 1099511627776 = (159532610965 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.lo) = q11EdgeS000G038082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082P08.l.hi = N3.frac (39883153175) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39883153175 : Int) * 274877906944 = (39883153175 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P08LogValue.hi) = q11EdgeS000G038082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082P08.a.lo = N3.frac (831400223827) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (831400223827 : Int) * 549755813888 = (831400223827 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G038082P08AtanValue.lo = q11EdgeS000G038082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082P08.a.hi = N3.frac (207850055957) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (207850055957 : Int) * 137438953472 = (207850055957 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G038082P08AtanValue.hi = q11EdgeS000G038082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082P08_exact : edge (q11EdgeS000G038082X - pinnedEdge 8) q11EdgeS000G038082Y = q11EdgeS000G038082P08 := by
  rw [q11EdgeS000G038082P08U_exact]
  exact q11EdgeS000G038082P08AtU_exact

end Li2Lean.P0.Q11Data
end
